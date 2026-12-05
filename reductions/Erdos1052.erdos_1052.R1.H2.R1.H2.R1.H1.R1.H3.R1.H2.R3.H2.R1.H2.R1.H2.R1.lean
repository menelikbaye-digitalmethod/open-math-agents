import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-!
# Counting branching vertices on a shifted-prime descent

The factorization ledger bounds the total number of odd factors of the simple
shifts by one per simple prime, plus their contributions to repeated primes.
Consequently each additional branching vertex is paid for by a Mersenne prime
or a valuation at a repeated prime. The strictly descending chain visits each
simple vertex at most once before hitting 2 or a repeated prime.

The largest-prime descent lemma is from @Anuraag-Tripathi's #61989, following
@Pixelstorm44's #48226. The coordinate ledger uses the canonical unitary
product identity and the argument of our earlier two-repeated-prime reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset

private theorem parent_spec {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ((p + 1).primeFactors.sup id).Prime ∧ (p + 1).primeFactors.sup id ∣ p+1 ∧ (p + 1).primeFactors.sup id < p := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have d : 2 ∣ p+1 := by omega
  have mem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,by omega⟩
  obtain ⟨r,hr,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,mem⟩ id
  have hm : (p + 1).primeFactors.sup id ∈ (p+1).primeFactors := by simpa [eq] using hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨rp,rd,?_⟩
  have ne : (p + 1).primeFactors.sup id ≠ p+1 := by
    rintro e
    rw [e] at rp
    have := hp.two_le
    have := (Nat.dvd_prime rp).mp d
    omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) rd
  have diff : (p + 1).primeFactors.sup id ≠ p := by
    intro e
    rw [e] at rd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp rd))
  omega

theorem classify {n p : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (hpn : p∈n.primeFactors) (odd : p≠2) : p∈P ∨ p∈S := by
  by_cases one : n.factorization p=1
  · exact Or.inl ((hp p).mpr ⟨hpn,odd,one⟩)
  · have pr := Nat.prime_of_mem_primeFactors hpn
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    exact Or.inr ((hs p).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

namespace EleventhLedger
open Finset

private theorem coordinate {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (prime : c.Prime) (odd : c≠2) :
    (∑ x ∈ n.primeFactors,(1+x^n.factorization x).factorization c) = n.factorization c := by
  have no : ¬c∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have eqn := congrArg (fun x : ℕ => x.factorization c)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun x _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add] at eqn
  exact eqn

theorem incoming {n c : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q,q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (prime : c.Prime) (odd : c≠2) :
    (∑ p∈P,(p+1).factorization c) ≤ n.factorization c := by
  have sub : P ⊆ n.primeFactors := fun p h => ((hp p).mp h).1
  rw [←coordinate hn prime odd]
  calc _ = ∑ p∈P,(1+p^n.factorization p).factorization c := by
           apply sum_congr rfl
           intro p pm
           rw [((hp p).mp pm).2.2,pow_one,add_comm]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

theorem total_to_repeated {n : ℕ} {P S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q,q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) :
    (∑ p∈P, ∑ c∈P∪S,(p+1).factorization c) ≤ P.card+∑c∈S,∑p∈P,(p+1).factorization c := by
  have dis : Disjoint P S := disjoint_left.mpr (by
    intro c cp cs
    obtain ⟨pr,_,dv⟩ := (hs c).mp cs
    have low := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dv
    have one := ((hp c).mp cp).2.2
    omega)
  rw [sum_comm,sum_union dis]
  apply Nat.add_le_add_right
  calc _ ≤ ∑_c∈P,1 := by
            apply sum_le_sum
            intro c h
            obtain ⟨mem,odd,one⟩ := (hp c).mp h
            exact (incoming hn hp (Nat.prime_of_mem_primeFactors mem) odd).trans one.le
       _ = _ := by simp

theorem closed {n p : ℕ} {P S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q,q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) (pm : p∈P) :
    ∀ c,c.Prime → c≠2 → c∣p+1 → c∈P∪S := by
  intro c prime odd hit
  have pos : 0<(p+1).factorization c := prime.factorization_pos_of_dvd (by omega) hit
  have le := single_le_sum (f:=fun z => (z+1).factorization c) (fun _ _ => Nat.zero_le _) pm
  have can := incoming hn hp prime odd
  have nonzero : 0<n.factorization c := pos.trans_le (le.trans can)
  by_cases one : n.factorization c=1
  · exact mem_union_left _ ((hp c).mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime,Nat.dvd_of_factorization_pos nonzero.ne', hn.2.ne'⟩,odd,one⟩)
  · exact mem_union_right _ ((hs c).mpr ⟨prime,odd,
      (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem one_of_odd_factor {U : Finset ℕ} {p z : ℕ}
    (closed : ∀ c,c.Prime → c≠2 → c∣p+1 → c∈U)
    (prime : z.Prime) (odd : z≠2) (hit : z∣p+1) :
    1≤∑ c∈U,(p+1).factorization c :=
  (prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) hit).trans_le
    (single_le_sum (f:=fun c => (p+1).factorization c) (fun _ _ => Nat.zero_le _) (closed z prime odd hit))

theorem two_of_odd_cofactor {U : Finset ℕ} {p : ℕ}
    (closed : ∀ c,c.Prime → c≠2 → c∣p+1 → c∈U)
    (high : 2100≤(p+1).primeFactors.sup id)
    (cofactor : ordCompl[2] ((p+1)/(p+1).primeFactors.sup id) ≠ 1) :
    2≤∑ c∈U,(p+1).factorization c := by
  let L := (p+1).primeFactors.sup id
  let d := (p+1)/L
  change 2100≤L at high
  change ordCompl[2] d ≠ 1 at cofactor
  have nz : (p+1).primeFactors.Nonempty := by
    by_contra no
    have empty := not_nonempty_iff_eq_empty.mp no
    simp [L,empty] at high
  obtain ⟨l,lm,leq⟩ := exists_mem_eq_sup (p+1).primeFactors nz id
  have hm : L∈(p+1).primeFactors := by simpa [L,leq] using lm
  have lp := Nat.prime_of_mem_primeFactors hm
  have ld := Nat.dvd_of_mem_primeFactors hm
  have lc := closed L lp (by omega) ld
  have eq : L*d = p+1 := Nat.mul_div_cancel' ld
  have dp : d≠0 := by intro e; simp [e] at eq
  obtain ⟨z,zp,zodd⟩ := Nat.exists_prime_and_dvd cofactor
  have z2 : z≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two dp zodd
  have zd := zodd.trans (Nat.ordCompl_dvd d 2)
  have zx : z∣p+1 := eq ▸ dvd_mul_of_dvd_right zd L
  have zc := closed z zp z2 zx
  by_cases same : z=L
  · subst z
    obtain ⟨k,hk⟩ := zd
    have sq : L^2∣p+1 := ⟨k,by rw [←eq,hk,pow_two]; ring⟩
    exact ((lp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp sq).trans
      (single_le_sum (f:=fun c => (p+1).factorization c) (fun _ _ => Nat.zero_le _) lc)
  · have zz := zp.factorization_pos_of_dvd (Nat.succ_ne_zero _) zx
    have ll := lp.factorization_pos_of_dvd (Nat.succ_ne_zero _) ld
    change 0<(p+1).factorization z at zz
    change 0<(p+1).factorization L at ll
    have rest := single_le_sum (f:=fun c => (p+1).factorization c) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨same,zc⟩ : z∈U.erase L)
    rw [←add_sum_erase _ (fun c => (p+1).factorization c) lc]
    omega

end EleventhLedger

namespace BranchCounter
open Finset

/-- A finite collection with at most one edge per vertex on average can
have no more branching vertices than leaves. A surplus of D additional
edges increases that allowance by D. -/
theorem branching_budget {P : Finset ℕ} (m : ℕ → ℕ) (D : ℕ)
    (capacity : (∑ p∈P,m p) ≤ P.card+D) :
    (P.filter (fun p => 2 ≤ m p)).card ≤ (P.filter (fun p => m p=0)).card+D := by
  classical
  have localBound (p : ℕ) : 1+(if 2 ≤ m p then 1 else 0) ≤
      m p+(if m p=0 then 1 else 0) := by split_ifs <;> omega
  have sumBound := sum_le_sum (s:=P) (f:=fun p => 1+(if 2 ≤ m p then 1 else 0))
    (g:=fun p => m p+(if m p=0 then 1 else 0)) (fun p _ => localBound p)
  rw [sum_add_distrib,sum_add_distrib] at sumBound
  simp only [sum_const,nsmul_eq_mul,mul_one,← card_filter,Nat.cast_id] at sumBound
  omega

/-- Charge each marked visit to its distinct input prime. A visit to the
boundary ends the part of the chain controlled by the set P. -/
theorem stopped {P B : Finset ℕ} {L f : ℕ → ℕ} {mark : ℕ → Prop}
    [DecidablePred mark] (hstep : ∀ p∈P, L p<p ∧ (L p∈P ∨ L p∈B ∨ L p=2))
    (hrec : ∀ p∈P, f p=f (L p)+(if mark p then 1 else 0))
    (initial : f 2=0) {K : ℕ} (boundary : ∀ b∈B,f b≤K) :
    ∀ p∈P, f p≤K+(P.filter mark).card := by
  classical
  let C := fun y : ℕ => P.filter (fun x => mark x ∧ x≤y)
  have mono {x y : ℕ} (le : x≤y) : C x⊆C y := fun _ h => by
    obtain ⟨pm,m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨pm,m,l.trans le⟩
  have recBound (p : ℕ) : p∈P → f p≤K+(C p).card := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro pm
      obtain ⟨lt,whereTo⟩ := hstep p pm
      have next : f (L p)≤K+(C (L p)).card := by
        rcases whereTo with inside|outside|at2
        · exact ih _ lt inside
        · exact (boundary _ outside).trans (Nat.le_add_right _ _)
        · rw [at2,initial]; exact Nat.zero_le _
      rw [hrec p pm]
      by_cases counted : mark p
      · have ss : C (L p) ⊂ C p := Finset.ssubset_iff_subset_ne.mpr ⟨mono lt.le,fun ee => by
          have hp : p∈C p := mem_filter.mpr ⟨pm,counted,le_rfl⟩
          rw [←ee] at hp
          exact (not_le_of_gt lt) (mem_filter.mp hp).2.2⟩
        have inc := card_lt_card ss
        simp only [if_pos counted]
        omega
      · have inc := card_le_card (mono lt.le)
        simp only [if_neg counted,add_zero]
        omega
  intro p pm
  exact (recBound p pm).trans (Nat.add_le_add_left (card_le_card
    (show C p ⊆ P.filter mark from fun _ hx => by
      obtain ⟨m,sz,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨m,sz⟩)) _)

end BranchCounter

/-- Among the simple odd primes, the number of shifts carrying at least two
odd factors, counted with multiplicity, is at most the number of Mersenne
primes plus the valuations at repeated primes coming from simple shifts. -/
theorem numerical_branching {n : ℕ} {P S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q,q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) :
    (P.filter (fun p => 2≤∑ c∈P∪S,(p+1).factorization c)).card ≤
      (P.filter (fun p => ∀ c∈(p+1).primeFactors,c=2)).card +
      ∑ z∈S,∑ p∈P,(p+1).factorization z := by
  classical
  let m (p : ℕ) := ∑ c∈P∪S,(p+1).factorization c
  have budget := BranchCounter.branching_budget (P:=P) m _ (EleventhLedger.total_to_repeated hn hs hp)
  apply budget.trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro p pm
  obtain ⟨pP,zero⟩ := mem_filter.mp pm
  apply mem_filter.mpr ⟨pP,?_⟩
  intro c cm
  by_contra odd
  have positive := EleventhLedger.one_of_odd_factor (EleventhLedger.closed hn hs hp pP)
    (Nat.prime_of_mem_primeFactors cm) odd (Nat.dvd_of_mem_primeFactors cm)
  change (∑c∈P∪S,(p+1).factorization c)=0 at zero
  omega

/-- Bound the number of simple prime components whose successors are powers
of two. This child involves no iteration of the largest-prime map. -/
def H1 : Prop :=
  let simple (n : ℕ) := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let pure (p : ℕ) := ∀ q∈(p+1).primeFactors,q=2
  let context (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) :=
    let a := padicValNat 2 n
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧
      (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44
  ∀ t : Fin 1100221, ∃ A : ℕ, ∀ n S, context t n S →
  ∀ M : Finset ℕ, (∀ p,p∈M ↔ p∈simple n ∧ pure p) → M.card≤A

/-- At one repeated prime z, bound the incoming valuation contributed by
simple odd prime shifts. Other sources of z do not enter this sum. -/
def H2 : Prop :=
  let simple (n : ℕ) := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let context (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) :=
    let a := padicValNat 2 n
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧
      (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44
  ∀ t : Fin 1100221, ∃ D : ℕ, ∀ n S, context t n S →
  ∀ z∈S,(∑ p∈simple n,(p+1).factorization z) ≤ D

/-- Control the continuation of the counter at the first repeated endpoint.
The predecessor has exponent one, and z is its largest shifted prime. -/
def H3 : Prop :=
  let simple (n : ℕ) := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let parent (x : ℕ) := (x+1).primeFactors.sup id
  let cofactor (x : ℕ) := (x+1)/parent x
  let marked (x : ℕ) := 2100≤parent x ∧ cofactor (parent x)<cofactor x ∧ ordCompl[2] (cofactor x)≠1
  let context (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) :=
    let a := padicValNat 2 n
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧
      (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ n S, context t n S →
  ∀ z∈S, (∃ u∈simple n,parent u=z) → ∀ f : ℕ → ℕ,
    f 2=0 → (∀ x,x.Prime → x≠2 → f x=f (parent x)+(if marked x then 1 else 0)) → f z≤K

theorem main : H1 → H2 → H3 →
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro mersenne repeats endpoint t
  let simple (n : ℕ) := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let parent (x : ℕ) := (x+1).primeFactors.sup id
  let cofactor (x : ℕ) := (x+1)/parent x
  let marked (x : ℕ) := 2100≤parent x ∧ cofactor (parent x)<cofactor x ∧ ordCompl[2] (cofactor x)≠1
  let pure (p : ℕ) := ∀ q∈(p+1).primeFactors,q=2
  let context (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) :=
    let a := padicValNat 2 n
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
      (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧
      (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ w S ≤ 2101/2097 ∧
      4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
        w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
        ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
      16∣a ∧ a%64≠32 ∧ 31∣n ∧
      (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
      607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
      (t:ℕ)∈S ∧ S.card≤44

  obtain ⟨A,capA⟩ := mersenne t
  obtain ⟨D,capD⟩ := repeats t
  obtain ⟨K,capK⟩ := endpoint t
  refine ⟨K+(A+44*D),?_⟩
  rintro p ⟨⟨n,S,hn,ns,hs,sz,weight,four,h3,h5,h7,h19,sparse,sixteen,dy,h31,gap,
    h607,h223,no433,no991,no1213,no1783,no3967,tm,count,pm,odd,notS,supplier⟩,_⟩ f at2 rec
  have ctx : context t n S :=
    ⟨hn,ns,hs,sz,weight,four,h3,h5,h7,h19,sparse,sixteen,dy,h31,gap,h607,h223,
      no433,no991,no1213,no1783,no3967,tm,count⟩
  let P := simple n
  have hp (q : ℕ) : q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1 := mem_filter
  have pp : p∈P := (classify hn hs hp pm odd).resolve_right notS
  let M := P.filter pure
  have boundM : M.card≤A := capA n S ctx M (fun _ => mem_filter)
  let B := S.filter (fun z => ∃ u∈P,parent u=z)
  have bounds (z : ℕ) (hz : z∈B) : f z≤K := by
    obtain ⟨zs,fromP⟩ := mem_filter.mp hz
    exact capK n S ctx z zs fromP f at2 rec
  have edge (x : ℕ) (xm : x∈P) : parent x<x ∧ (parent x∈P ∨ parent x∈B ∨ parent x=2) := by
    obtain ⟨pr,odd,_⟩ := (hp x).mp xm
    obtain ⟨cp,div,smaller⟩ := parent_spec (Nat.prime_of_mem_primeFactors pr) odd
    refine ⟨smaller,?_⟩
    by_cases two : parent x=2
    · exact Or.inr (Or.inr two)
    · rcases mem_union.mp (EleventhLedger.closed hn hs hp xm _ cp two div) with simpleChild|repeatChild
      · exact Or.inl simpleChild
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨repeatChild,x,xm,rfl⟩))
  have recurrence (x : ℕ) (xP : x∈P) :=
    rec x (Nat.prime_of_mem_primeFactors ((hp x).mp xP).1) ((hp x).mp xP).2.1
  have stopped := BranchCounter.stopped (mark:=marked) edge recurrence at2 bounds p pp
  have counted : P.filter marked ⊆ P.filter
      (fun x => 2≤∑ c∈P∪S,(x+1).factorization c) := by
    intro x xm
    obtain ⟨xP,larg,_,co⟩ := mem_filter.mp xm
    exact mem_filter.mpr ⟨xP,EleventhLedger.two_of_odd_cofactor
      (EleventhLedger.closed hn hs hp xP) larg co⟩
  have branch := numerical_branching hn hs hp
  have repeated : (∑ z∈S,∑x∈P,(x+1).factorization z) ≤ 44*D := by
    calc _ ≤ ∑ _z∈S,D := sum_le_sum (fun z hz => capD n S ctx z hz)
         _ = S.card*D := by simp
         _ ≤ _ := Nat.mul_le_mul_right D count
  have pureCount : (P.filter (fun x => ∀ c∈(x+1).primeFactors,c=2)).card ≤ A := boundM
  exact stopped.trans (Nat.add_le_add_left
    ((card_le_card counted).trans (branch.trans (Nat.add_le_add pureCount repeated))) K)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H2_R1
