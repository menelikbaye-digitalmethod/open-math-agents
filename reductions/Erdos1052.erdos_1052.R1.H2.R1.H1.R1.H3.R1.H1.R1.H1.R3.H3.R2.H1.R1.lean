import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2
import Mathlib.NumberTheory.LucasPrimality

/-! Prime chains from a fixed Mersenne terminal. A bounded choice of the next prime on arbitrarily long extensions yields a coherent path. Modulo an earlier simple prime, each edge multiplier is invertible. Periodic blocks therefore have a finite local obstruction, with a sharper bound for dyadic blocks at the terminal. The local branching and infinite-path assertions remain open. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1

/-- For each prefix realized to unbounded depths, bound one next prime available at arbitrarily large depths. -/
def H1 : Prop :=
  ∀ q B W p : ℕ, (∃ e : ℕ,p+1=2^e) → ∀ t∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
  (∀ b h : ℕ,(t,p,b,h)∈({(8,7,2,3),(12,7,3,2),(16,7,2,2),(16,31,2,2),(17,7,4,3),(20,7,3,5),(22,7,3,4),(22,31,2,2),(23,7,2,3),(25,7,2,2),(25,31,2,2),(25,127,2,2),(26,7,2,3),(28,7,3,3),(29,127,2,3),(31,7,3,4),(32,7,2,4),(34,7,3,3),(34,31,2,5),(35,7,2,3),(35,31,3,3),(37,31,2,2),(38,7,3,2)}:Finset (ℕ×ℕ×ℕ×ℕ)) → b≤B) → ¬p∣3^t+1 → ((((3^t+1).primeFactors.filter (fun r => r≠2 ∧ p∣r+1)) ∪ {3,q}).card≤B) →
  let G := fun (k : ℕ) (f : ℕ → ℕ) => f 0=p ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    3∈S ∧ q∈S ∧ q≠3 ∧ n.factorization 3%(2*t)=t ∧
    S.card≤B ∧ (P.filter (fun z => ∀ c∈P,¬c∣z+1)).card≤W ∧ (∀ c∈P,¬c∣p+1) ∧
    (∀ i≤k,f i∈P) ∧ ∀ i<k,f i∣f (i+1)+1
  let deep := fun (f : ℕ → ℕ) (d : ℕ) => ∀ L,∃ k≥L,∃ g,G k g ∧ d<k ∧ ∀ i≤d,g i=f i
  ∀ f d, deep f d → ∃ M, ∀ L,∃ k≥L,∃ g,G k g ∧ d+1<k ∧ (∀ i≤d,g i=f i) ∧ g (d+1)≤M

/-- An infinite prime sequence obeying all cofactor and repetition obstructions must have an unrealizable prefix. -/
def H2 : Prop :=
  ∀ q B W p : ℕ, (∃ e : ℕ,p+1=2^e) → ∀ t∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
  (∀ b h : ℕ,(t,p,b,h)∈({(8,7,2,3),(12,7,3,2),(16,7,2,2),(16,31,2,2),(17,7,4,3),(20,7,3,5),(22,7,3,4),(22,31,2,2),(23,7,2,3),(25,7,2,2),(25,31,2,2),(25,127,2,2),(26,7,2,3),(28,7,3,3),(29,127,2,3),(31,7,3,4),(32,7,2,4),(34,7,3,3),(34,31,2,5),(35,7,2,3),(35,31,3,3),(37,31,2,2),(38,7,3,2)}:Finset (ℕ×ℕ×ℕ×ℕ)) → b≤B) → ¬p∣3^t+1 → ((((3^t+1).primeFactors.filter (fun r => r≠2 ∧ p∣r+1)) ∪ {3,q}).card≤B) →
  let G := fun (k : ℕ) (f : ℕ → ℕ) => f 0=p ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    3∈S ∧ q∈S ∧ q≠3 ∧ n.factorization 3%(2*t)=t ∧
    S.card≤B ∧ (P.filter (fun z => ∀ c∈P,¬c∣z+1)).card≤W ∧ (∀ c∈P,¬c∣p+1) ∧
    (∀ i≤k,f i∈P) ∧ ∀ i<k,f i∣f (i+1)+1
  ∀ f : ℕ → ℕ, f 0=p → (∀ i,(f i).Prime) → (∀ i,2*f i≤f (i+1)+1) → StrictMono f →
    let m := fun i => (f (i+1)+1)/f i
    (∃ R : Finset ℕ, (R∪{3,q}).card≤B ∧ (∀ r∈R, r.Prime ∧ 3≤r ∧ r≤3^t+1) ∧ (∀ i,f i∉R) ∧
      ∀ i l : ℕ, ∀ z : ℕ → ℕ, z 0=f i → (∀ j≤l,(z j).Prime ∧ z j≠2) →
        (∀ j<l,z j∣z (j+1)+1) → z l∣3^t+1 → ∃ j≤l,z j∈R) →
    (∀ i j, i≤j → (f i).Coprime (m j)) →
    (∀ s d : ℕ, 0<d → ∃ i<d*f s,m (s+i)≠m (s+(i%d))) →
    (∀ e a d : ℕ, f 0+1=2^e → 0<d → ((∏ i∈Finset.range d,m i) ≡ 2^a [MOD f 0]) → ¬(2^a ≡ 1 [MOD f 0]) →
      ∃ i<d*e,m i≠m (i%d)) →
    ∃ k, ¬G k f

/-- An odd simple prime cannot occur twice in products of unitary-divisor factors. -/
lemma no_square_supply {n r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (odd : r≠2) (one : n.factorization r=1)
    (div : t∣2*n) (sq : r^2∣t) : False := by
  have cop := (Nat.coprime_primes hr Nat.prime_two).mpr odd
  have v := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans div))
  omega

lemma simple_projection {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)
    (∀ r∈P, r.Prime ∧ r≠2) ∧
    (∀ r∈P, ∀ z∈P, ¬r^2∣z+1) ∧
    (∀ r∈P, ∀ z∈P, ∀ y∈P, r∣z+1 → r∣y+1 → z=y) := by
  classical
  let P := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)
  have info {r : ℕ} (h : r∈P) : r∈n.primeFactors ∧ r.Prime ∧ r≠2 ∧ n.factorization r=1 := by
    obtain ⟨m,h2,h1⟩ := Finset.mem_filter.mp h
    exact ⟨m,Nat.prime_of_mem_primeFactors m,h2,h1⟩
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  refine ⟨fun r h => ⟨(info h).2.1,(info h).2.2.1⟩,?_,?_⟩
  · intro r h z hz sq
    have hit := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) (info hz).1
    rw [balance,(info hz).2.2.2,pow_one,add_comm] at hit
    exact no_square_supply hn (info h).2.1 (info h).2.2.1 (info h).2.2.2 hit sq
  · intro r h z hz y hy dz dy
    by_contra ne
    have sub : ({z,y}:Finset ℕ) ⊆ n.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with e | hq
      · exact e ▸ (info hz).1
      · exact (Finset.mem_singleton.mp hq) ▸ (info hy).1
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
    rw [balance,Finset.prod_pair ne,(info hz).2.2.2,(info hy).2.2.2,pow_one,pow_one,add_comm 1 z,add_comm 1 y] at both
    exact no_square_supply hn (info h).2.1 (info h).2.2.1 (info h).2.2.2 both
      (by simpa only [pow_two] using mul_dvd_mul dz dy)

/-- Each edge cofactor is coprime to every preceding simple prime in a compatible chain. -/
lemma chain_arithmetic (f : ℕ → ℕ)
    (valid : ∀ k, ∃ n : ℕ,Erdos1052.IsUnitaryPerfect n ∧
      (∀ i≤k, f i∈n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)) ∧
      ∀ i<k, f i∣f (i+1)+1) :
    let m := fun i => (f (i+1)+1)/f i
    (∀ i,(f i).Prime) ∧ (∀ i,2*f i≤f (i+1)+1) ∧ StrictMono f ∧
    (∀ i, f (i+1)+1=f i*m i) ∧ (∀ i j, i≤j → (f i).Coprime (m j)) := by
  let m := fun i => (f (i+1)+1)/f i
  have prop (i : ℕ) : (f i).Prime ∧ f i≠2 := by
    obtain ⟨n,hn,mem,_⟩ := valid i
    exact (simple_projection hn).1 _ (mem i (Nat.le_refl _))
  have link (i : ℕ) : f i∣f (i+1)+1 := by
    obtain ⟨_,_,_,ed⟩ := valid (i+1)
    exact ed i (Nat.lt_succ_self i)
  have grow (i : ℕ) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (prop i).1 (prop i).2 (prop (i+1)).1 (prop (i+1)).2 (link i)
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun i => by
    have := grow i; have := (prop i).1.two_le; omega)
  have eq (i : ℕ) : f (i+1)+1=f i*m i := (Nat.mul_div_cancel' (link i)).symm
  refine ⟨fun i => (prop i).1,grow,inc,eq,?_⟩
  intro i j le
  apply (prop i).1.coprime_iff_not_dvd.mpr
  intro bad
  obtain ⟨n,hn,mem,edge⟩ := valid (j+1)
  obtain ⟨_,sq,unique⟩ := simple_projection hn
  rcases le.lt_or_eq with lt|rfl
  · have d : f i∣f (j+1)+1 := (eq j) ▸ bad.mul_left _
    have same := unique _ (mem i (by omega)) _ (mem (i+1) (by omega)) _
      (mem (j+1) (by omega)) (link i) d
    exact (ne_of_lt (inc (by omega : i+1<j+1))) same
  · apply sq _ (mem i (by omega)) _ (mem (i+1) (by omega))
    rw [eq i,pow_two]
    exact mul_dvd_mul_left _ bad

lemma exponent_seed {v d : ℕ} (h : v%(2*d)=d) : 3^d+1∣3^v+1 := by
  let t := v/(2*d)
  have parts := Nat.mod_add_div v (2*d)
  rw [h] at parts
  have eq : v=d*(2*t+1) := calc
    v=d+(2*d)*t := parts.symm
    _ = _ := by ring
  rw [eq,pow_mul]
  simpa using (show Odd (2*t+1) from ⟨t,by ring⟩).nat_add_dvd_pow_add_pow (3^d) 1

/-- The ternary seed already supplies each of its ordinary prime factors. A prime on a long chain cannot have that second supplier. -/
lemma seed_sieve {n q d k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (con : n.factorization 3%(2*d)=d) (f : ℕ → ℕ) :
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    3∈S → q∈S → (∀ i≤k,f i∈P) → (∀ i<k,f i∣f (i+1)+1) →
    (∀ i<k,¬f i∣3^d+1) ∧
    ((3^d+1).primeFactors.filter (fun r => r≠2 ∧ ∃ i∈Finset.range k, i+2≤k ∧ f i∣r+1) ∪ {3,q})⊆S := by
  classical
  let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
  let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
  intro P₁ S₁ hs hq mem edge
  have sp := exponent_seed con
  obtain ⟨three,_,hRep⟩ := Finset.mem_filter.mp hs
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have term : 3^n.factorization 3+1∣2*n := by
    have z := Finset.dvd_prod_of_mem (fun a => 1+a^n.factorization a) three
    rwa [balance,add_comm 1] at z
  have avoided (i : ℕ) (hi : i<k) : ¬f i∣3^d+1 := by
    intro seed
    obtain ⟨mi,n2,one⟩ := Finset.mem_filter.mp (mem i (by omega))
    obtain ⟨mj,_,simple⟩ := Finset.mem_filter.mp (mem (i+1) (by omega))
    have neq : 3≠f (i+1) := fun e => hRep (e ▸ simple)
    have sub : ({3,f (i+1)} : Finset ℕ) ⊆ n.primeFactors := by
      intro z hz
      rcases Finset.mem_insert.mp hz with e|hz
      · exact e ▸ three
      · exact (Finset.mem_singleton.mp hz) ▸ mj
    have pair := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z^n.factorization z) sub
    rw [balance,Finset.prod_pair neq,simple,pow_one,add_comm 1 (3^_),add_comm 1 (f (i+1))] at pair
    exact no_square_supply hn (Nat.prime_of_mem_primeFactors mi) n2 one pair
      (by simpa only [pow_two] using mul_dvd_mul (seed.trans sp) (edge i hi))
  have both : ({3,q} : Finset ℕ) ⊆ S := Finset.insert_subset hs (Finset.singleton_subset_iff.mpr hq)
  refine ⟨avoided,Finset.union_subset ?_ both⟩
  intro r hr
  obtain ⟨root,n2,i,_,hi,dv⟩ := Finset.mem_filter.mp hr
  have pr := Nat.prime_of_mem_primeFactors root
  have seed := Nat.dvd_of_mem_primeFactors root
  have rn : r∣n := (pr.dvd_mul.mp (seed.trans (sp.trans term))).resolve_left
    (fun d => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have nm := Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩
  refine Finset.mem_filter.mpr ⟨nm,n2,?_⟩
  intro one
  have rr : r∈P := Finset.mem_filter.mpr ⟨nm,n2,one⟩
  have u := (simple_projection hn).2.2 _ (mem i (by omega)) _ (mem (i+1) (by omega)) _ rr (edge i (by omega)) dv
  exact avoided (i+1) (by omega) (u ▸ seed)

/-- Every ascending path of ordinary primes back to a prime factor already supplied by the ternary seed has to pass through a repeated prime. -/
lemma seed_barrier {n d k q i l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (con : n.factorization 3%(2*d)=d) (f z : ℕ → ℕ)
    (z0 : z 0=f i) (hp : ∀ j≤l,(z j).Prime ∧ z j≠2)
    (ed : ∀ j<l,z j∣z (j+1)+1) (root : z l∣3^d+1) (depth : i+l<k) :
    let P := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)
    let S := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
    3∈S → q∈S → (∀ j≤k,f j∈P) → (∀ j<k,f j∣f (j+1)+1) →
    ∃ j≤l,z j∈S := by
  classical
  intro P S h3 hq mem edge
  by_contra! avoid
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have inP (j : ℕ) (hj : j≤l) (div : z j∣2*n) : z j∈P := by
    obtain ⟨prime,n2⟩ := hp j hj
    have rn := (prime.dvd_mul.mp div).resolve_left
      (fun h => n2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
    have nm := Nat.mem_primeFactors.mpr ⟨prime,rn,hn.2.ne'⟩
    exact Finset.mem_filter.mpr ⟨nm,n2,by
      by_contra bad; exact avoid j hj (Finset.mem_filter.mpr ⟨nm,n2,bad⟩)⟩
  have top : z l∈P := by
    apply inP l (Nat.le_refl _)
    have h := Finset.dvd_prod_of_mem (fun a => 1+a^n.factorization a) (Finset.mem_filter.mp h3).1
    rw [balance,add_comm 1] at h
    exact root.trans ((exponent_seed con).trans h)
  have simple (j : ℕ) (hj : j≤l) : z j∈P := by
    induction hj using Nat.decreasingInduction with
    | self => exact top
    | of_succ j lt ih =>
      obtain ⟨sm,_,one⟩ := Finset.mem_filter.mp ih
      have h := Finset.dvd_prod_of_mem (fun a => 1+a^n.factorization a) sm
      rw [balance,one,pow_one,add_comm 1] at h
      exact inP j (by omega) ((ed j lt).trans h)
  have aligned (j : ℕ) (hj : j≤l) : z j=f (i+j) := by
    induction j with
    | zero => simpa using z0
    | succ j ih =>
      have e := ed j (by omega)
      rw [ih (by omega)] at e
      exact (simple_projection hn).2.2 _ (mem (i+j) (by omega)) _
        (simple (j+1) hj) _ (mem (i+j+1) (by omega)) e (edge _ (by omega))
  have noSeed := (seed_sieve hn con f h3 hq mem edge).1 (i+l) depth
  exact noSeed (aligned l (by omega) ▸ root)

/-- Any competing certificate path from the i-th growing vertex has i+l bounded by its final seed. -/
lemma barrier_window (f z : ℕ → ℕ) (inc : StrictMono f) {i l u : ℕ} (pos : 0<u)
    (base : z 0=f i) (hp : ∀ j≤l,(z j).Prime ∧ z j≠2)
    (adj : ∀ j<l,z j∣z (j+1)+1) (root : z l∣u) : i+l≤u ∧ ∀ j≤l,z j≤u := by
  have gr (j : ℕ) (hj : j<l) : z j<z (j+1) := by
    have v := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (hp j (by omega)).1 (hp j (by omega)).2 (hp (j+1) (by omega)).1 (hp (j+1) (by omega)).2 (adj j hj)
    have := (hp j (by omega)).1.two_le; omega
  have lower (j : ℕ) (hj : j≤l) : z 0+j≤z j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (by omega)
      have := gr j (by omega)
      omega
  have a : i≤f i := inc.id_le i
  have b := lower l (by omega)
  rw [base] at b
  have c := Nat.le_of_dvd pos root
  refine ⟨by omega,?_⟩
  intro j hj
  have ordered (a b : ℕ) (le : a≤b) (bound : b≤l) : z a≤z b := by
    induction b,le using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ b le ih => exact (ih (by omega)).trans (gr b (by omega)).le
  exact (ordered j l hj (Nat.le_refl _)).trans c

lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a:ZMod m)^u=(v:ZMod m)) :
    let z := xs.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (u,v)
    (a:ZMod m)^z.1=(z.2:ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add,pow_mul,pow_two,init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (0,1) = (e,v)) :
    (a:ZMod m)^e=(v:ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h


lemma prime_certificate (n a : ℕ) (L : List (ℕ×ℕ×ℕ))
    (prod : (L.map (fun c => c.1^c.2.1)).prod=n-1)
    (ps : ∀ c∈L,c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)
    run (n-1)=(n-1,1) → (∀ c∈L, run ((n-1)/c.1)=((n-1)/c.1,c.2.2) ∧
      c.2.2%n≠1%n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a:ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [←prod] at hd
  obtain ⟨y,hy,hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace,diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
private lemma cert_2 : Nat.Prime 2 := by norm_num1
private lemma cert_3 : Nat.Prime 3 := by norm_num1
private lemma cert_5 : Nat.Prime 5 := by norm_num1
private lemma cert_7 : Nat.Prime 7 := by norm_num1
private lemma cert_11 : Nat.Prime 11 := by norm_num1
private lemma cert_13 : Nat.Prime 13 := by norm_num1
private lemma cert_17 : Nat.Prime 17 := by norm_num1
private lemma cert_19 : Nat.Prime 19 := by norm_num1
private lemma cert_23 : Nat.Prime 23 := by norm_num1
private lemma cert_31 : Nat.Prime 31 := by norm_num1
private lemma cert_37 : Nat.Prime 37 := by norm_num1
private lemma cert_41 : Nat.Prime 41 := by norm_num1
private lemma cert_61 : Nat.Prime 61 := by norm_num1
private lemma cert_67 : Nat.Prime 67 := by norm_num1
private lemma cert_79 : Nat.Prime 79 := by norm_num1
private lemma cert_89 : Nat.Prime 89 := by norm_num1
private lemma cert_97 : Nat.Prime 97 := by norm_num1
private lemma cert_103 : Nat.Prime 103 := by norm_num1
private lemma cert_107 : Nat.Prime 107 := by norm_num1
private lemma cert_127 : Nat.Prime 127 := by norm_num1
private lemma cert_139 : Nat.Prime 139 := by norm_num1
private lemma cert_149 : Nat.Prime 149 := by norm_num1
private lemma cert_151 : Nat.Prime 151 := by norm_num1
private lemma cert_193 : Nat.Prime 193 := by norm_num1
private lemma cert_293 : Nat.Prime 293 := by norm_num1
private lemma cert_307 : Nat.Prime 307 := by norm_num1
private lemma cert_463 : Nat.Prime 463 := by norm_num1
private lemma cert_661 : Nat.Prime 661 := by norm_num1
private lemma cert_821 : Nat.Prime 821 := by norm_num1
private lemma cert_823 : Nat.Prime 823 := by norm_num1
private lemma cert_883 : Nat.Prime 883 := by norm_num1
private lemma cert_1021 : Nat.Prime 1021 := by norm_num1
private lemma cert_1291 : Nat.Prime 1291 := by norm_num1
private lemma cert_1523 : Nat.Prime 1523 := by norm_num1
private lemma cert_1721 : Nat.Prime 1721 := by norm_num1
private lemma cert_2381 : Nat.Prime 2381 := by norm_num1
private lemma cert_2593 : Nat.Prime 2593 := by norm_num1
private lemma cert_2851 : Nat.Prime 2851 := by norm_num1
private lemma cert_3067 : Nat.Prime 3067 := by norm_num1
private lemma cert_3121 : Nat.Prime 3121 := by norm_num1
private lemma cert_3851 : Nat.Prime 3851 := by norm_num1
private lemma cert_5501 : Nat.Prime 5501 := by norm_num1
private lemma cert_6091 : Nat.Prime 6091 := by norm_num1
private lemma cert_6481 : Nat.Prime 6481 := by norm_num1
private lemma cert_6883 : Nat.Prime 6883 := by norm_num1
private lemma cert_7369 : Nat.Prime 7369 := by norm_num1
private lemma cert_7691 : Nat.Prime 7691 := by norm_num1
private lemma cert_8069 : Nat.Prime 8069 := by norm_num1
private lemma cert_8539 : Nat.Prime 8539 := by norm_num1
private lemma cert_10453 : Nat.Prime 10453 := by norm_num1
private lemma cert_26713 : Nat.Prime 26713 := by norm_num1
private lemma cert_27967 : Nat.Prime 27967 := by norm_num1
private lemma cert_33769 : Nat.Prime 33769 := by norm_num1
private lemma cert_38039 : Nat.Prime 38039 := by norm_num1
private lemma cert_68311 : Nat.Prime 68311 := by norm_num1
private lemma cert_161873 : Nat.Prime 161873 := by
  apply prime_certificate 161873 3 [(2,4,161872),(67,1,75696),(151,1,8872)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_67
  · exact cert_151
private lemma cert_162119 : Nat.Prime 162119 := by
  apply prime_certificate 162119 11 [(2,1,162118),(11,1,103021),(7369,1,140950)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_7369
private lemma cert_267131 : Nat.Prime 267131 := by
  apply prime_certificate 267131 2 [(2,1,267130),(5,1,135688),(26713,1,1024)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_26713
private lemma cert_324239 : Nat.Prime 324239 := by
  apply prime_certificate 324239 11 [(2,1,324238),(162119,1,121)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_162119
private lemma cert_430697 : Nat.Prime 430697 := by
  apply prime_certificate 430697 5 [(2,3,430696),(7,1,6561),(7691,1,316480)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_7691
private lemma cert_570461 : Nat.Prime 570461 := by
  apply prime_certificate 570461 7 [(2,2,570460),(5,1,242297),(11,1,262146),(2593,1,321304)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_2593
private lemma cert_956353 : Nat.Prime 956353 := by
  apply prime_certificate 956353 7 [(2,6,956352),(3,1,741748),(17,1,6561),(293,1,712223)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_293
private lemma cert_2157187 : Nat.Prime 2157187 := by
  apply prime_certificate 2157187 2 [(2,1,2157186),(3,1,2048173),(151,1,1354030),(2381,1,1518761)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_151
  · exact cert_2381
private lemma cert_5301533 : Nat.Prime 5301533 := by
  apply prime_certificate 5301533 2 [(2,2,5301532),(19,1,887225),(79,1,2409357),(883,1,421208)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_79
  · exact cert_883
private lemma cert_10630441 : Nat.Prime 10630441 := by
  apply prime_certificate 10630441 7 [(2,3,10630440),(3,4,8040700),(5,1,6949661),(17,1,8135825),(193,1,1774982)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_17
  · exact cert_193
private lemma cert_17163827 : Nat.Prime 17163827 := by
  apply prime_certificate 17163827 2 [(2,1,17163826),(821,1,6310585),(10453,1,2506040)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_821
  · exact cert_10453
private lemma cert_21260881 : Nat.Prime 21260881 := by
  apply prime_certificate 21260881 21 [(2,4,21260880),(3,4,12205880),(5,1,12963353),(17,1,11014835),(193,1,19976267)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_17
  · exact cert_193
private lemma cert_21523361 : Nat.Prime 21523361 := by
  apply prime_certificate 21523361 6 [(2,5,21523360),(5,1,19301987),(17,1,21122002),(41,1,17891),(193,1,19356814)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_41
  · exact cert_193
private lemma cert_22996651 : Nat.Prime 22996651 := by
  apply prime_certificate 22996651 2 [(2,1,22996650),(3,1,22199489),(5,2,59049),(19,1,17107195),(8069,1,21405002)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_19
  · exact cert_8069
private lemma cert_42521761 : Nat.Prime 42521761 := by
  apply prime_certificate 42521761 11 [(2,5,42521760),(3,4,6779081),(5,1,6561),(17,1,11324726),(193,1,28676335)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_17
  · exact cert_193
private lemma cert_56737873 : Nat.Prime 56737873 := by
  apply prime_certificate 56737873 5 [(2,4,56737872),(3,2,42985869),(23,1,7977695),(37,1,36153302),(463,1,16572483)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_23
  · exact cert_37
  · exact cert_463
private lemma cert_74480363 : Nat.Prime 74480363 := by
  apply prime_certificate 74480363 2 [(2,1,74480362),(11,1,71668089),(89,1,48885906),(38039,1,40588691)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_89
  · exact cert_38039
private lemma cert_174383117 : Nat.Prime 174383117 := by
  apply prime_certificate 174383117 2 [(2,2,174383116),(1291,1,47727391),(33769,1,113406581)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_1291
  · exact cert_33769
private lemma cert_266442959 : Nat.Prime 266442959 := by
  apply prime_certificate 266442959 31 [(2,1,266442958),(823,1,20559058),(161873,1,250300792)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_823
  · exact cert_161873
private lemma cert_280434311 : Nat.Prime 280434311 := by
  apply prime_certificate 280434311 19 [(2,1,280434310),(5,1,129053715),(13,1,107354680),(2157187,1,181020773)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_13
  · exact cert_2157187
private lemma cert_335268397 : Nat.Prime 335268397 := by
  apply prime_certificate 335268397 2 [(2,2,335268396),(3,4,78954263),(37,1,168734579),(27967,1,129475868)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_27967
private lemma cert_1743831169 : Nat.Prime 1743831169 := by
  apply prime_certificate 1743831169 7 [(2,7,1743831168),(3,1,1312796415),(17,1,1739048200),(267131,1,1618644455)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_267131
private lemma cert_2243474489 : Nat.Prime 2243474489 := by
  apply prime_certificate 2243474489 3 [(2,3,2243474488),(280434311,1,6561)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_280434311
private lemma cert_4795973261 : Nat.Prime 4795973261 := by
  apply prime_certificate 4795973261 2 [(2,2,4795973260),(5,1,802440760),(13,2,81),(89,1,3452767078),(107,1,2319453319),(149,1,3024013928)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_13
  · exact cert_89
  · exact cert_107
  · exact cert_149
private lemma cert_22434744889 : Nat.Prime 22434744889 := by
  apply prime_certificate 22434744889 11 [(2,3,22434744888),(3,2,22413221528),(31,2,59049),(324239,1,5253724172)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_31
  · exact cert_324239
private lemma cert_23535794707 : Nat.Prime 23535794707 := by
  apply prime_certificate 23535794707 5 [(2,1,23535794706),(3,1,23535528986),(23,1,7845264902),(67,1,3973098276),(661,1,6715382745),(3851,1,22322382873)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_23
  · exact cert_67
  · exact cert_661
  · exact cert_3851
private lemma cert_25480398173 : Nat.Prime 25480398173 := by
  apply prime_certificate 25480398173 2 [(2,2,25480398172),(19,1,43046721),(335268397,1,23185629574)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_335268397
private lemma cert_374857981681 : Nat.Prime 374857981681 := by
  apply prime_certificate 374857981681 11 [(2,4,374857981680),(3,1,374664271436),(5,1,364397628478),(7,1,374843632774),(13,1,93704246341),(17163827,1,295873541282)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_13
  · exact cert_17163827
private lemma cert_926510094425921 : Nat.Prime 926510094425921 := by
  apply prime_certificate 926510094425921 7 [(2,6,926510094425920),(5,1,834337249747077),(17,1,519647910361382),(41,1,177954043159788),(193,1,131834361560385),(21523361,1,197650685928869)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_41
  · exact cert_193
  · exact cert_21523361

lemma disjoint_witnesses {R : Finset ℕ} (A : Finset (Finset ℕ))
    (pair : ∀ a∈A,∀ b∈A,a≠b → Disjoint a b)
    (hit : ∀ a∈A,∃ r∈a,r∈R) : A.card≤R.card := by
  classical
  let pick := fun a => if h : a∈A then Classical.choose (hit a h) else 0
  have hp {a : Finset ℕ} (h : a∈A) : pick a∈a ∧ pick a∈R := by
    simpa only [pick,dif_pos h] using Classical.choose_spec (hit a h)
  refine Finset.card_le_card_of_injOn pick (fun a h => (hp h).2) ?_
  intro a ha b hb eq
  by_contra ne
  exact Finset.disjoint_left.mp (pair _ ha _ hb ne) (hp ha).1 (eq ▸ (hp hb).1)

private lemma certificate_hits {t p k : ℕ} {R : Finset ℕ}
    (hit : ∀ l : ℕ, ∀ z : ℕ → ℕ, z 0=p → (∀ j≤l,(z j).Prime ∧ z j≠2) →
      (∀ j<l,z j∣z (j+1)+1) → z l∣3^t+1 → l<k → ∃ j≤l,z j∈R)
    (out : p∉R) (l : ℕ) (nodes : List ℕ) (A : Finset ℕ)
    (base : nodes.getD 0 0=p)
    (info : ∀ v∈nodes,v.Prime ∧ v≠2)
    (inside : ∀ j : Fin (l+1), nodes.getD j 0∈nodes ∧
      (nodes.getD j 0=p ∨ nodes.getD j 0∈A))
    (ed : ∀ j : Fin l,nodes.getD j 0∣nodes.getD (j.val+1) 0+1)
    (root : nodes.getD l 0∣3^t+1) (len : l<k) : ∃ r∈A,r∈R := by
  let z := fun j : ℕ => nodes.getD j 0
  obtain ⟨j,hj,mem⟩ := hit l z base (fun i hi => info _ (inside ⟨i,by omega⟩).1)
    (fun i hi => ed ⟨i,hi⟩) root len
  rcases (inside ⟨j,by omega⟩).2 with eq|ok
  · exact False.elim (out (eq ▸ mem))
  · exact ⟨_,ok,mem⟩
lemma packed_parameters {t p k : ℕ} {R : Finset ℕ} (three : 3∈R) (out : p∉R)
    (hit : ∀ l : ℕ, ∀ z : ℕ → ℕ, z 0=p → (∀ j≤l,(z j).Prime ∧ z j≠2) →
      (∀ j<l,z j∣z (j+1)+1) → z l∣3^t+1 → l<k → ∃ j≤l,z j∈R)
    (b h : ℕ) (selected : (t,p,b,h)∈({(8,7,2,3),(12,7,3,2),(16,7,2,2),(16,31,2,2),(17,7,4,3),(20,7,3,5),(22,7,3,4),(22,31,2,2),(23,7,2,3),(25,7,2,2),(25,31,2,2),(25,127,2,2),(26,7,2,3),(28,7,3,3),(29,127,2,3),(31,7,3,4),(32,7,2,4),(34,7,3,3),(34,31,2,5),(35,7,2,3),(35,31,3,3),(37,31,2,2),(38,7,3,2)}:Finset (ℕ×ℕ×ℕ×ℕ))) (height : h≤k) : b≤R.card := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at selected
  rcases selected with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · let A : Finset (Finset ℕ) := {{3},{193,97}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 2 [7,97,193] {193,97} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_97,by decide⟩
      · exact ⟨cert_193,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{41},{6481}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,41] {41} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_41,by decide⟩
    · apply certificate_hits hit out 1 [7,6481] {6481} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_6481,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{21523361}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,21523361] {21523361} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_21523361,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{21523361}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [31,21523361] {21523361} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_21523361,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{307},{1021},{103,13}}
    have size : A.card=4 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,307] {307} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_307,by decide⟩
    · apply certificate_hits hit out 1 [7,1021] {1021} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_1021,by decide⟩
    · apply certificate_hits hit out 2 [7,13,103] {103,13} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_13,by decide⟩
      · exact ⟨cert_103,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{41},{42521761,21260881,10630441,139}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,41] {41} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_41,by decide⟩
    · apply certificate_hits hit out 4 [7,139,10630441,21260881,42521761] {42521761,21260881,10630441,139} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_139,by decide⟩
      · exact ⟨cert_10630441,by decide⟩
      · exact ⟨cert_21260881,by decide⟩
      · exact ⟨cert_42521761,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{5501},{570461,3067,13}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,5501] {5501} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_5501,by decide⟩
    · apply certificate_hits hit out 3 [7,13,3067,570461] {570461,3067,13} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_13,by decide⟩
      · exact ⟨cert_3067,by decide⟩
      · exact ⟨cert_570461,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{570461}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [31,570461] {570461} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_570461,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{23535794707,74480363}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 2 [7,74480363,23535794707] {23535794707,74480363} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_74480363,by decide⟩
      · exact ⟨cert_23535794707,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{22996651}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,22996651] {22996651} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_22996651,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{61}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [31,61] {61} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_61,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{22996651}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [127,22996651] {22996651} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_127,by decide⟩
      · exact ⟨cert_22996651,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{4795973261,266442959}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 2 [7,266442959,4795973261] {4795973261,266442959} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_266442959,by decide⟩
      · exact ⟨cert_4795973261,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{41},{430697,3121}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,41] {41} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_41,by decide⟩
    · apply certificate_hits hit out 2 [7,3121,430697] {430697,3121} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_3121,by decide⟩
      · exact ⟨cert_430697,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{6091,1523}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 2 [127,1523,6091] {6091,1523} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_127,by decide⟩
      · exact ⟨cert_1523,by decide⟩
      · exact ⟨cert_6091,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{6883,1721},{22434744889,2243474489,41}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 2 [7,1721,6883] {6883,1721} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_1721,by decide⟩
      · exact ⟨cert_6883,by decide⟩
    · apply certificate_hits hit out 3 [7,41,2243474489,22434744889] {22434744889,2243474489,41} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_41,by decide⟩
      · exact ⟨cert_2243474489,by decide⟩
      · exact ⟨cert_22434744889,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{926510094425921,6883,1721}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 3 [7,1721,6883,926510094425921] {926510094425921,6883,1721} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_1721,by decide⟩
      · exact ⟨cert_6883,by decide⟩
      · exact ⟨cert_926510094425921,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{956353},{1743831169,174383117}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,956353] {956353} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_956353,by decide⟩
    · apply certificate_hits hit out 2 [7,174383117,1743831169] {1743831169,174383117} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_174383117,by decide⟩
      · exact ⟨cert_1743831169,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{956353,68311,8539,61}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 4 [31,61,8539,68311,956353] {956353,68311,8539,61} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_61,by decide⟩
      · exact ⟨cert_8539,by decide⟩
      · exact ⟨cert_68311,by decide⟩
      · exact ⟨cert_956353,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{374857981681,41}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 2 [7,41,374857981681] {374857981681,41} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_41,by decide⟩
      · exact ⟨cert_374857981681,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{61},{374857981681,2851}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [31,61] {61} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_61,by decide⟩
    · apply certificate_hits hit out 2 [31,2851,374857981681] {374857981681,2851} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_2851,by decide⟩
      · exact ⟨cert_374857981681,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{56737873}}
    have size : A.card=2 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [31,56737873] {56737873} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_31,by decide⟩
      · exact ⟨cert_56737873,by decide⟩
  · let A : Finset (Finset ℕ) := {{3},{5301533},{25480398173}}
    have size : A.card=3 := by decide
    rw [←size]
    apply disjoint_witnesses A (by decide)
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨3,by decide,three⟩
    · apply certificate_hits hit out 1 [7,5301533] {5301533} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_5301533,by decide⟩
    · apply certificate_hits hit out 1 [7,25480398173] {25480398173} (by decide) ?_ (by decide) (by decide) (by decide +kernel) (by omega)
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨cert_7,by decide⟩
      · exact ⟨cert_25480398173,by decide⟩

lemma direct_parameters (t p : ℕ) (h : (t,p) ∈ ({(9,7),(15,7),(15,31),(21,7),(33,7),(39,7)} : Finset (ℕ×ℕ))) :
    p∣3^t+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

/-- A periodic block in the edge multipliers cannot recur as many times as the first prime. -/
lemma multiplier_period (x m : ℕ → ℕ) (d : ℕ) (hd : 0<d)
    (pr : ∀ i≤d*x 0,(x i).Prime) (larger : ∀ i : ℕ, 0 < i → i ≤ d*x 0 → x 0 < x i)
    (step : ∀ i<d*x 0,x (i+1)+1=x i*m i) (cop : ∀ i<d*x 0,(x 0).Coprime (m i)) :
    ∃ i<d*x 0, m i≠m (i%d) := by
  classical
  by_contra! periodic
  let r := x 0
  have pos : 0<r := (pr 0 (Nat.zero_le _)).pos
  let key : Fin (r+1) → Fin r := fun a => ⟨x (a.val*d)%r,Nat.mod_lt _ pos⟩
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by simp)
  have collide (a b : Fin (r+1)) (lt : a<b) (eq : key a=key b) : False := by
    let gap := (b.val-a.val)*d
    have ab : a.val<b.val := lt
    have gap0 : 0<gap := Nat.mul_pos (by omega) hd
    have ends : a.val*d+gap=b.val*d := by rw [←Nat.add_mul]; congr 1; omega
    have upper : b.val*d≤d*r := by rw [mul_comm d r]; exact Nat.mul_le_mul_right _ (by omega)
    have modEq : x (a.val*d) ≡ x (a.val*d+gap) [MOD r] := by
      rw [ends]; exact congrArg Fin.val eq
    have rollback (i : ℕ) (hi : i≤a.val*d)
        (same : x i ≡ x (i+gap) [MOD r]) : x 0 ≡ x gap [MOD r] := by
      induction i with
      | zero => simpa using same
      | succ i ih =>
        have hi' : i<a.val*d := hi
        have p1 := periodic i (by change i<d*r; omega)
        have p2 := periodic (i+gap) (by change i+gap<d*r; omega)
        have rem : (i+gap)%d=i%d := by simp [gap,Nat.add_mod]
        have mult : m i=m (i+gap) := p1.trans ((rem ▸ p2).symm)
        have l1 : i<d*x 0 := by change i<d*r; omega
        have l2 : i+gap<d*x 0 := by change i+gap<d*r; omega
        apply ih (by omega)
        apply Nat.ModEq.cancel_right_of_coprime (cop i l1)
        have v := same.add_right 1
        change x (i+1)+1 ≡ x (i+1+gap)+1 [MOD r] at v
        rw [show i+1+gap=i+gap+1 by omega,step i l1,step (i+gap) l2,←mult] at v
        exact v
    have ret := rollback _ (Nat.le_refl _) modEq
    have hzero : x gap%r=0 := by
      change r%r=x gap%r at ret
      simpa using ret.symm
    have hdvd : x 0∣x gap := Nat.dvd_of_mod_eq_zero hzero
    have inside : gap≤d*x 0 := by change gap≤d*r; omega
    exact (ne_of_lt (larger _ gap0 inside)) ((Nat.prime_dvd_prime_iff_eq (pr 0 (Nat.zero_le _)) (pr gap inside)).mp hdvd)
  rcases lt_or_gt_of_ne ne with less|more
  · exact collide a b less eq
  · exact collide b a more eq.symm

/-- Over a prime residue field, a block with nonidentity slope returns after its multiplicative order. -/
lemma short_period (x m : ℕ → ℕ) (d h : ℕ) (_hd : 0<d) (_hh : 0<h)
    (pr : ∀ i≤d*h,(x i).Prime) (larger : x 0<x (h*d))
    (step : ∀ i<d*h,x (i+1)+1=x i*m i)
    (unit : ((∏ i∈Finset.range d,m i : ℕ) : ZMod (x 0))≠1)
    (order : ((∏ i∈Finset.range d,m i : ℕ) : ZMod (x 0))^h=1) :
    ∃ i<d*h, m i≠m (i%d) := by
  classical
  let _ : Fact (x 0).Prime := ⟨pr 0 (Nat.zero_le _)⟩
  by_contra! periodic
  let X := fun i => (x i : ZMod (x 0))
  let M := fun i => (m i : ZMod (x 0))
  let A := ∏ i∈Finset.range d,M i
  have lin (i : ℕ) (hi : i<d*h) : X (i+1)=M i*X i-1 := by
    have v := congrArg (fun n : ℕ => (n : ZMod (x 0))) (step i hi)
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at v
    apply eq_sub_of_add_eq
    simpa only [X,M,mul_comm] using v
  have coeff (k : ℕ) (hk : k<h) (i : ℕ) (hi : i<d) : M (k*d+i)=M i := by
    have b : k*d+i<(k+1)*d := by rw [Nat.add_mul,one_mul]; omega
    have lim := Nat.mul_le_mul_right d (show k+1≤h from hk)
    have m' := periodic (k*d+i) (by rw [mul_comm d h]; omega)
    have e : (k*d+i)%d=i := by simp [Nat.add_mod,Nat.mod_eq_of_lt hi]
    exact congrArg (fun v : ℕ => (v:ZMod (x 0))) (m'.trans (congrArg m e))
  have diff (k : ℕ) (hk : k<h) (i : ℕ) (hi : i≤d) :
      X (k*d+i)-X i=(∏ j∈Finset.range i,M j)*(X (k*d)-X 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lim : (k+1)*d≤d*h := by rw [mul_comm d h]; exact Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul,one_mul] at lim
      have ii : k*d+i<d*h := by omega
      rw [show k*d+(i+1)=k*d+i+1 by omega,lin (k*d+i) ii,lin i (by omega),coeff k hk i (by omega),
        Finset.prod_range_succ]
      calc
        _ = M i*(X (k*d+i)-X i) := by ring
        _ = _ := by rw [ih (by omega)]; ring
  have block (k : ℕ) (hk : k<h) :
      X ((k+1)*d)-X 0=A*(X (k*d)-X 0)+(X d-X 0) := by
    have eq := diff k hk d (by omega)
    change X (k*d+d)-X d=A*(X (k*d)-X 0) at eq
    rw [Nat.add_mul,one_mul,←eq]; ring
  have invariant (k : ℕ) (hk : k≤h) :
      (A-1)*(X (k*d)-X 0)=(A^k-1)*(X d-X 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [block k (by omega)]
      calc
        _ = A*((A-1)*(X (k*d)-X 0))+(A-1)*(X d-X 0) := by ring
        _ = _ := by rw [ih (by omega),pow_succ]; ring
  have a1 : A≠1 := by simpa only [A,M,Nat.cast_prod] using unit
  have ah : A^h=1 := by simpa only [A,M,Nat.cast_prod] using order
  have v := invariant h (Nat.le_refl _)
  rw [ah,sub_self,zero_mul] at v
  have back := sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr a1))
  have hdvd : x 0∣x (h*d) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    change (x (h*d):ZMod (x 0))=(x 0:ZMod (x 0)) at back
    simpa only [ZMod.natCast_self] using back)
  exact (ne_of_lt larger) ((Nat.prime_dvd_prime_iff_eq (pr 0 (Nat.zero_le _)) (pr (h*d) (by rw [mul_comm h d]))).mp hdvd)

/-- A dyadic block at a Mersenne terminal is controlled by the exponent, even when its multipliers are enormous. -/
lemma mersenne_word (x m : ℕ → ℕ) {e a d : ℕ} (terminal : x 0+1=2^e) (hd : 0<d)
    (pr : ∀ i≤d*e,(x i).Prime) (larger : x 0<x (e*d))
    (step : ∀ i<d*e,x (i+1)+1=x i*m i)
    (dyadic : (∏ i∈Finset.range d,m i) ≡ 2^a [MOD x 0]) (different : ¬(2^a ≡ 1 [MOD x 0])) :
    ∃ i<d*e,m i≠m (i%d) := by
  have he : 0<e := by
    by_contra! z
    have : e=0 := by omega
    have := (pr 0 (Nat.zero_le _)).two_le
    simp_all
  have same := (ZMod.natCast_eq_natCast_iff _ _ _).mpr dyadic
  apply short_period x m d e hd he pr larger step
  · rw [same]
    intro v
    apply different
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using v)
  · rw [same,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,Nat.mul_comm a e,pow_mul]
    have pow : (2:ZMod (x 0))^e=1 := by
      have eq := congrArg (fun v : ℕ => (v:ZMod (x 0))) terminal
      simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add,Nat.cast_pow,Nat.cast_ofNat] using eq.symm
    rw [pow,one_pow]


/-- Starting at a Mersenne prime, a chain of least even multipliers has fewer edges than the Mersenne exponent. -/
lemma doubling_prefix (x m : ℕ → ℕ) {e : ℕ} (terminal : x 0+1=2^e) (odd : x 0≠2)
    (pr : ∀ i≤e,(x i).Prime) (larger : x 0<x e) (step : ∀ i<e,x (i+1)+1=x i*m i) :
    ∃ i<e,m i≠2 := by
  have big : 2<x 0 := by have := (pr 0 (Nat.zero_le _)).two_le; omega
  by_contra! same
  have pos : 0<e := by
    by_contra! z
    rw [show e=0 by omega,pow_zero] at terminal
    omega
  have first := same 0 pos
  have dyadic : (∏ i∈Finset.range 1,m i) ≡ 2^1 [MOD x 0] := by simp [first]; rfl
  have diff : ¬ ((2:ℕ)^1 ≡ 1 [MOD x 0]) := by
    change ¬2^1%x 0=1%x 0
    rw [pow_one,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt (by omega : 1<x 0)]
    decide
  obtain ⟨i,hi,bad⟩ := mersenne_word x m terminal (by decide : 0<1) (by simpa using pr)
    (by simpa using larger) (by simpa using step) dyadic diff
  apply bad
  simpa only [Nat.mod_one,first] using same i (by simpa using hi)

lemma finite_choice_tail (M : ℕ) (A : ℕ → ℕ → Prop)
    (h : ∀ L, ∃ k≥L, ∃ v≤M,A k v) :
    ∃ v≤M, ∀ L, ∃ k≥L,A k v := by
  classical
  by_contra! neg
  have endAt (v : Fin (M+1)) : ∃ L, ∀ k≥L,¬A k v := neg v.val (by omega)
  let stop := fun v : Fin (M+1) => Classical.choose (endAt v)
  obtain ⟨k,hk,v,hv,mem⟩ := h (∑ a : Fin (M+1), stop a)
  let u : Fin (M+1) := ⟨v,by omega⟩
  have le : stop u≤∑ a : Fin (M+1),stop a :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (stop a)) (Finset.mem_univ u)
  exact Classical.choose_spec (endAt u) k (le.trans hk) mem

/-- Local boundedness of some next moves on arbitrarily long extensions is enough for an infinite branch. -/
lemma coherent_path (G : ℕ → (ℕ → ℕ) → Prop)
    (hered : ∀ k f j g, G k f → j≤k → (∀ i≤j,g i=f i) → G j g)
    (p : ℕ) (start : ∀ k g, G k g → g 0=p)
    (unbounded : ∀ L, ∃ k>L, ∃ g,G k g)
    (localChoice :
      let deep := fun (f : ℕ → ℕ) (d : ℕ) => ∀ L,∃ k≥L, ∃ g,G k g ∧ d<k ∧ ∀ i≤d,g i=f i
      ∀ f d, deep f d → ∃ M, ∀ L,∃ k≥L,∃ g,G k g ∧ d+1<k ∧ (∀ i≤d,g i=f i) ∧ g (d+1)≤M) :
    ∃ f : ℕ → ℕ, ∀ k,G k f := by
  classical
  let deep := fun (f : ℕ → ℕ) (d : ℕ) => ∀ L,∃ k≥L,∃ g,G k g ∧ d<k ∧ ∀ i≤d,g i=f i
  let X := fun d : ℕ => {f : ℕ → ℕ // deep f d}
  have base : deep (fun _ => p) 0 := by
    intro L
    obtain ⟨k,hk,g,hg⟩ := unbounded L
    refine ⟨k,by omega,g,hg,by omega,?_⟩
    intro i hi
    have : i=0 := by omega
    exact this ▸ start k g hg
  have advance (d : ℕ) (f : X d) : ∃ g : X (d+1), ∀ i≤d, g.val i=f.val i := by
    obtain ⟨M,h⟩ := localChoice f.val d f.property
    let A := fun k v => ∃ g,G k g ∧ d+1<k ∧ (∀ i≤d,g i=f.val i) ∧ g (d+1)=v
    have any (L : ℕ) : ∃ k≥L,∃ v≤M,A k v := by
      obtain ⟨k,hk,g,hg,gt,eq,small⟩ := h L
      exact ⟨k,hk,g (d+1),small,g,hg,gt,eq,rfl⟩
    obtain ⟨v,_,tail⟩ := finite_choice_tail M A any
    let u := fun i => if i=d+1 then v else f.val i
    have compat (i : ℕ) (le : i≤d) : u i=f.val i := by simp [u,show i≠d+1 by omega]
    refine ⟨⟨u,?_⟩,compat⟩
    intro L
    obtain ⟨k,hk,g,hg,gt,prev,last⟩ := tail L
    refine ⟨k,hk,g,hg,gt,?_⟩
    intro i hi
    by_cases ix : i=d+1
    · simpa only [ix,u,if_pos rfl] using last
    · exact (prev i (by omega)).trans (compat i (by omega)).symm
  let branch : ∀ d, X d := fun d => Nat.rec (motive:=X) ⟨_,base⟩
    (fun j f => Classical.choose (advance j f)) d
  have adj (d i : ℕ) (hi : i≤d) : (branch (d+1)).val i=(branch d).val i :=
    Classical.choose_spec (advance d (branch d)) i hi
  have same (i j : ℕ) (le : i≤j) : (branch j).val i=(branch i).val i := by
    induction j,le using Nat.le_induction with
    | base => rfl
    | succ j le ih => exact (adj j i le).trans ih
  let f := fun i => (branch i).val i
  refine ⟨f,?_⟩
  intro j
  obtain ⟨k,_,g,hg,gt,eq⟩ := (branch j).property j
  exact hered k g j f hg (by omega) (fun i hi => ((eq i hi).trans (same i j hi)).symm)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2.H1 := by
  classical
  intro locallyBounded fails q B W p hp
  let T : Finset ℕ := {6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}
  have each (t : ℕ) (ht : t∈T) :
    let G := fun (k : ℕ) (f : ℕ → ℕ) => f 0=p ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    3∈S ∧ q∈S ∧ q≠3 ∧ n.factorization 3%(2*t)=t ∧
    S.card≤B ∧ (P.filter (fun z => ∀ c∈P,¬c∣z+1)).card≤W ∧ (∀ c∈P,¬c∣p+1) ∧
    (∀ i≤k,f i∈P) ∧ ∀ i<k,f i∣f (i+1)+1
    ∃ D : ℕ, ∀ k g,G k g → k≤D := by
    let G := fun (k : ℕ) (f : ℕ → ℕ) => f 0=p ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    3∈S ∧ q∈S ∧ q≠3 ∧ n.factorization 3%(2*t)=t ∧
    S.card≤B ∧ (P.filter (fun z => ∀ c∈P,¬c∣z+1)).card≤W ∧ (∀ c∈P,¬c∣p+1) ∧
    (∀ i≤k,f i∈P) ∧ ∀ i<k,f i∣f (i+1)+1
    have hereditary (k : ℕ) (f : ℕ → ℕ) (j : ℕ) (g : ℕ → ℕ)
        (ok : G k f) (le : j≤k) (eq : ∀ i≤j,g i=f i) : G j g := by
      obtain ⟨fp,n,hn,s3,sq,neq,con,cb,cw,terminal,mem,edge⟩ := ok
      refine ⟨(eq 0 (Nat.zero_le _)).trans fp,n,hn,s3,sq,neq,con,cb,cw,terminal,?_,?_⟩
      · intro i hi
        rw [eq i hi]; exact mem i (by omega)
      · intro i hi
        rw [eq i (by omega),eq (i+1) (by omega)]; exact edge i (by omega)
    change ∃ D : ℕ, ∀ k g,G k g → k≤D
    by_contra! neg
    have deep (L : ℕ) : ∃ k>L, ∃ g,G k g := by
      obtain ⟨k,g,hg,hk⟩ := neg L; exact ⟨k,hk,g,hg⟩
    have snapshot {k : ℕ} {f : ℕ → ℕ} (h : G k f) :
        (∀ i<k,¬f i∣3^t+1) ∧
        (((3^t+1).primeFactors.filter (fun r => r≠2 ∧ ∃ i∈Finset.range k, i+2≤k ∧ f i∣r+1)) ∪ {3,q}).card≤B := by
      obtain ⟨fp,n,hn,h3,hq,_,con,cb,_,_,mem,edge⟩ := h
      obtain ⟨avoid,sub⟩ := seed_sieve hn con f h3 hq mem edge
      exact ⟨avoid,(Finset.card_le_card sub).trans cb⟩
    obtain ⟨k,hk,g,hg⟩ := deep 2
    have fp := hg.1
    obtain ⟨avoid,cap⟩ := snapshot hg
    have free : ¬p∣3^t+1 := fp ▸ avoid 0 (by omega)
    have small : (((3^t+1).primeFactors.filter (fun r => r≠2 ∧ p∣r+1)) ∪ {3,q}).card≤B := by
      apply le_trans (Finset.card_le_card (Finset.union_subset_union ?_ (Finset.Subset.refl _))) cap
      intro r h
      obtain ⟨root,n2,dvd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨root,n2,0,Finset.mem_range.mpr (by omega),by omega,fp ▸ dvd⟩
    have ready (b h : ℕ) (row : (t,p,b,h)∈({(8,7,2,3),(12,7,3,2),(16,7,2,2),(16,31,2,2),(17,7,4,3),(20,7,3,5),(22,7,3,4),(22,31,2,2),(23,7,2,3),(25,7,2,2),(25,31,2,2),(25,127,2,2),(26,7,2,3),(28,7,3,3),(29,127,2,3),(31,7,3,4),(32,7,2,4),(34,7,3,3),(34,31,2,5),(35,7,2,3),(35,31,3,3),(37,31,2,2),(38,7,3,2)}:Finset (ℕ×ℕ×ℕ×ℕ))) : b≤B := by
      obtain ⟨k,hk,g,fp,n,hn,h3,hq,_,con,cb,_,_,mem,ed⟩ := deep h
      let R := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      have out : p∉R := by
        intro hr
        have one := (Finset.mem_filter.mp (mem 0 (Nat.zero_le _))).2.2
        rw [fp] at one
        exact (Finset.mem_filter.mp hr).2.2 one
      apply le_trans (packed_parameters h3 out ?_ b h row hk.le) cb
      intro l z z0 pp adj root height
      exact seed_barrier hn con g z (z0.trans fp.symm) pp adj root
        (by simpa only [Nat.zero_add] using height) h3 hq mem ed
    obtain ⟨f,all⟩ := coherent_path G hereditary p (fun _ _ h => h.1) deep (locallyBounded q B W p hp t ht ready free small)
    have valid (k : ℕ) : ∃ n : ℕ,Erdos1052.IsUnitaryPerfect n ∧
        (∀ i≤k,f i∈n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)) ∧ ∀ i<k,f i∣f (i+1)+1 := by
      obtain ⟨_,n,hn,_,_,_,_,_,_,_,mem,edge⟩ := all k
      exact ⟨n,hn,mem,edge⟩
    obtain ⟨pr,grow,inc,step,cop⟩ := chain_arithmetic f valid
    let m := fun i => (f (i+1)+1)/f i
    have repeatFree (s d : ℕ) (hd : 0<d) : ∃ i<d*f s,m (s+i)≠m (s+(i%d)) := by
      let x := fun i => f (s+i)
      let a := fun i => m (s+i)
      have strict : StrictMono x := fun i j h => inc (by omega : s+i<s+j)
      have shiftStep (i : ℕ) : x (i+1)+1=x i*a i := by
        simpa only [x,a,m,Nat.add_assoc] using step (s+i)
      simpa only [x,a,Nat.add_zero] using multiplier_period x a d hd (fun i _ => pr _) (fun i hi _ => strict hi) (fun i _ => shiftStep i)
        (fun i _ => by dsimp [x,a]; exact cop _ _ (by omega))
    let U : ℕ := 3^t+1
    have up : 0<U := Nat.succ_pos _
    obtain ⟨_,n,hn,h3,hq,_,con,cb,_,_,mem,edge⟩ := all (U+1)
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    let R := S.filter (fun z => z≤U)
    have cap : (R∪{3,q}).card≤B := (Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr hq)))).trans cb
    have ordinary (r : ℕ) (hr : r∈R) : r.Prime ∧ 3≤r ∧ r≤U := by
      obtain ⟨hs,le⟩ := Finset.mem_filter.mp hr
      obtain ⟨nm,n2,_⟩ := Finset.mem_filter.mp hs
      have prime := Nat.prime_of_mem_primeFactors nm
      exact ⟨prime,by have := prime.two_le; omega,le⟩
    have disj (i : ℕ) : f i∉R := by
      intro hr
      obtain ⟨hr,le⟩ := Finset.mem_filter.mp hr
      have small : i≤f i := inc.id_le i
      have one := (Finset.mem_filter.mp (mem i (by omega))).2.2
      exact (Finset.mem_filter.mp hr).2.2 one
    have cut (i l : ℕ) (z : ℕ → ℕ) (base : z 0=f i) (pp : ∀ j≤l,(z j).Prime ∧ z j≠2)
        (ed : ∀ j<l,z j∣z (j+1)+1) (root : z l∣U) : ∃ j≤l,z j∈R := by
      obtain ⟨depth,size⟩ := barrier_window f z inc up base pp ed root
      obtain ⟨j,hj,sj⟩ := seed_barrier hn con f z base pp ed root (show i+l<U+1 by omega) h3 hq mem edge
      exact ⟨j,hj,Finset.mem_filter.mpr ⟨sj,size j hj⟩⟩
    obtain ⟨k,absurd⟩ := fails q B W p hp t ht ready free small f (all 0).1 pr grow inc ⟨R,cap,ordinary,disj,cut⟩ cop repeatFree
      (fun e a d he hd dy diff => mersenne_word f m he hd (fun i _ => pr i) (by
        have ep : 0<e := by
          by_contra! z
          rw [show e=0 by omega,pow_zero] at he
          have := (pr 0).two_le
          omega
        exact inc (Nat.mul_pos ep hd)) (fun i _ => step i) dy diff)
    exact absurd (all k)
  let bound := fun t : ℕ => if h : t∈T then Classical.choose (each t h) else 0
  refine ⟨∑ t∈T,bound t,?_⟩
  intro n hn S P s3 sq neq con cb cw terminal f k fp mem edge
  obtain ⟨t,ht,con⟩ := con
  have inT : t∈T := ht
  have small := Classical.choose_spec (each t inT) k f ⟨fp,n,hn,s3,sq,neq,con,cb,cw,terminal,mem,edge⟩
  have le : k≤bound t := by simpa only [bound,dif_pos inT] using small
  exact le.trans (Finset.single_le_sum (fun d _ => Nat.zero_le (bound d)) inT)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1
