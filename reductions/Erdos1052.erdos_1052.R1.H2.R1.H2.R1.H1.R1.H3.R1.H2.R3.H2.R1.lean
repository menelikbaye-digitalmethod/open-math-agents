import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3

/-!
# Largest-prime-factor descent for simple primes supplied by repeated components

For an odd prime p descend to the largest prime divisor r of p+1, with cofactor
d = (p+1)/r. All paths terminate at 2. At a strict rise of the cofactor in the
reverse direction, the first hypothesis controls the multiplicity of each prime
in p+1 for a fixed parent. The second counts rises along a single path.
At a supplied prime congruent to 1 modulo 4 with parent below 2100,
the core balance and a squarefree divisor sieve leave only 37633.
The constant-tail permutation argument extends the power-of-two cofactor argument
of the earlier 19-core chain reduction by @Pixelstorm44 to arbitrary cofactors.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1

/-- Largest prime divisor of p+1. Its values are used only at odd primes. -/
private def parent (p : ℕ) := (p+1).primeFactors.sup id

private def cofactor (p : ℕ) := (p+1) / parent p

private def Down (p r : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ parent p = r

private theorem parent_spec {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (parent p).Prime ∧ parent p ∣ p+1 ∧ parent p < p := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have d : 2 ∣ p+1 := by omega
  have mem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,by omega⟩
  obtain ⟨r,hr,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,mem⟩ id
  have hm : parent p ∈ (p+1).primeFactors := by simpa [parent,eq] using hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨rp,rd,?_⟩
  have ne : parent p ≠ p+1 := by
    rintro e
    rw [e] at rp
    have := hp.two_le
    have := (Nat.dvd_prime rp).mp d
    omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) rd
  have diff : parent p ≠ p := by
    intro e
    rw [e] at rd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp rd))
  omega

private lemma split {p r : ℕ} (h : Down p r) : cofactor p * r = p+1 := by
  rw [← h.2.2]
  exact Nat.div_mul_cancel (parent_spec h.1 h.2.1).2.1

/-- Count strict increases of the cofactors when the descent is read from 2 upwards.
At the root cofactor 2 = 1, so the first upward step is counted. -/
private def rises (p : ℕ) : ℕ :=
  if h : p.Prime ∧ p ≠ 2 then
    rises (parent p) + (if cofactor (parent p) < cofactor p then 1 else 0)
  else 0
termination_by p
decreasing_by exact (parent_spec h.1 h.2).2.2

private def Flat (p r : ℕ) := Down p r ∧ cofactor p ≤ cofactor r

/-- An infinite growing prime chain with nonincreasing cofactors would have a
constant tail. Modulo a prime on the tail larger than that cofactor, the affine
recurrence is a permutation and eventually returns to zero. -/
private theorem flat_wf : WellFounded Flat := by
  classical
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  have prime (i : ℕ) : (f i).Prime := by
    have d := (h i).1
    rw [← d.2.2]
    exact (parent_spec d.1 d.2.1).1
  have strict : StrictMono f := strictMono_nat_of_lt_succ (fun i => by
    have d := (h i).1
    rw [← d.2.2]
    exact (parent_spec d.1 d.2.1).2.2)
  have mono : Antitone (fun i => cofactor (f i)) :=
    antitone_nat_of_succ_le (fun i => (h i).2)
  have ex : ∃ v, ∃ j, cofactor (f j) = v := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  let a := Nat.find ex
  have stable {i : ℕ} (hi : j ≤ i) : cofactor (f i) = a := by
    apply Nat.le_antisymm
    · exact (mono hi).trans_eq hj
    · exact Nat.find_min' ex ⟨i,rfl⟩
  let k := j+a+1
  let r := f k
  have ar : a < r := by
    have := strict.id_le k
    dsimp [r,k] at *
    omega
  have apos : 0 < a := by
    have eq := split (h k).1
    rw [stable (i:=k+1) (by dsimp [k]; omega)] at eq
    by_contra! zero
    simp [show a=0 by omega] at eq
  let : Fact r.Prime := ⟨prime k⟩
  let u : (ZMod r)ˣ := Units.mk0 (a : ZMod r) (by
    intro z
    exact ar.not_ge (Nat.le_of_dvd apos ((ZMod.natCast_eq_zero_iff a r).mp z)))
  let perm : Equiv.Perm (ZMod r) :=
    (Units.mulLeft u).trans (Equiv.subRight (1 : ZMod r))
  have recurrence (i : ℕ) : (f (k+i+1) : ZMod r) = perm (f (k+i) : ZMod r) := by
    have eq := split (h (k+i)).1
    rw [stable (i:=k+i+1) (by dsimp [k]; omega)] at eq
    have cast := congrArg (fun x : ℕ => (x : ZMod r)) eq
    push_cast at cast
    change _ = (a : ZMod r) * _ - 1
    linear_combination -cast
  have iter (i : ℕ) : (f (k+i) : ZMod r) = (perm ^ i) (r : ZMod r) := by
    induction i with
    | zero => simp [r]
    | succ i ih => rw [← Nat.add_assoc,recurrence,ih,pow_succ',Equiv.Perm.mul_apply]
  let t := orderOf perm
  have tp : 0 < t := orderOf_pos perm
  have z : (f (k+t) : ZMod r) = 0 := by rw [iter,pow_orderOf_eq_one]; simp [r]
  have d := (ZMod.natCast_eq_zero_iff _ _).mp z
  exact (strict (by omega : k < k+t)).ne
    ((Nat.prime_dvd_prime_iff_eq (prime k) (prime (k+t))).mp d)

/-- Membership in the simple-prime family whose uniform bound is requested. -/
private def Supplied (t : Fin 1100221) (p : ℕ) : Prop :=
  ∃ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) ∧
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
    4 ∣ padicValNat 2 n ∧ 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
    16 ∣ padicValNat 2 n ∧ padicValNat 2 n % 64 ≠ 32 ∧ 31 ∣ n ∧
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) ∧
    607 ∣ n ∧ 223 ∣ n ∧ ¬ 433 ∣ n ∧ ¬ 991 ∣ n ∧ ¬ 1213 ∣ n ∧ ¬ 1783 ∣ n ∧ ¬ 3967 ∣ n ∧
    (t : ℕ) ∈ S ∧ S.card ≤ 44 ∧ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S ∧
    (∃ q ∈ S, p ∣ 1 + q ^ n.factorization q)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

set_option maxHeartbeats 1200000 in
private lemma read_source {t : Fin 1100221} {p : ℕ} (h : Supplied t p) :
    ∃ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n ∧
      (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) ∧
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) ∧ (∀ z ∈ S, 2100 ≤ z) ∧
      3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 607 ∣ n ∧
      ¬ 61 ∣ n ∧ ¬ 1213 ∣ n ∧ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S ∧
      (∃ q ∈ S, p ∣ 1 + q ^ n.factorization q) := by
  obtain ⟨n,S,hn,_,spec,large,weight,_,a,b,c,d,_,_,_,e,small,f,g,_,_,h1213,_,_,_,_,
    mem,odd,simple,supply⟩ := h
  have size z hz := And.intro ((spec z).mp hz).1 (large z hz)
  refine ⟨n,S,hn,spec,size,adm_ge_2100 size weight,a,b,c,d,e,g,f,?_,h1213,mem,odd,simple,supply⟩
  intro hd
  exact (by decide : ¬ (61=2 ∨ 61=3 ∨ 61=5 ∨ 61=7 ∨ 61=19 ∨ 61=31)) (small 61 (by decide) hd (by decide))

private lemma exponent_one {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (spec : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (pp : p.Prime) (p2 : p ≠ 2) (pd : p ∣ n) (ps : p ∉ S) : n.factorization p = 1 := by
  have pos := pp.factorization_pos_of_dvd hn pd
  have lt : ¬ 2 ≤ n.factorization p := fun he =>
    ps ((spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn).mpr he⟩)
  omega

private lemma component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    1 + p^n.factorization p ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

/-- At a supplied prime an odd repeated factor of p+1 belongs to the repeated
kernel of any realizing number, so it is at least 2100. -/
theorem repeated_first_step {t : Fin 1100221} {p q : ℕ} (hs : Supplied t p)
    (qp : q.Prime) (rep : 2 ≤ (p+1).factorization q) :
    (q = 2 ∧ p % 4 = 3) ∨ 2100 ≤ q := by
  have hd := (qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr rep
  by_cases two : q=2
  · subst q
    norm_num at hd
    exact Or.inl ⟨rfl,by omega⟩
  obtain ⟨n,S,hn,spec,_,large,_,_,_,_,_,_,_,_,_,mem,p2,ps,_⟩ := read_source hs
  have eq := exponent_one hn.2.ne' spec (Nat.prime_of_mem_primeFactors mem) p2
    (Nat.dvd_of_mem_primeFactors mem) ps
  have div := component hn mem
  rw [eq,pow_one,add_comm] at div
  have cop := (Nat.coprime_primes qp Nat.prime_two).mpr two
  exact Or.inr (large q ((spec q).mpr ⟨qp,two,(cop.pow_left 2).dvd_of_dvd_mul_left (hd.trans div)⟩))

/-- An even exponent in the supplying component forces the 1 mod 4 branch. -/
theorem even_supplier {p z e : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (he : Even e)
    (hd : p ∣ 1 + z^e) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨k,rfl⟩ := he
  have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at zero
  rw [pow_add] at zero
  have sq : ((z : ZMod p)^k)^2 = -1 := by rw [pow_two]; linear_combination zero
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  omega

private theorem core_gap {q : ℕ}
    (small : q < 2100)
    (h : (q+1) * (∏ x ∈ ({3,5,7,19,31,223,607} : Finset ℕ), (x+1)) <
      2 * (q * ∏ x ∈ ({3,5,7,19,31,223,607} : Finset ℕ), x)) : False := by
  have e1 : ∏ x ∈ ({3,5,7,19,31,223,607} : Finset ℕ), (x+1) = 16735272960 := by decide
  have e2 : ∏ x ∈ ({3,5,7,19,31,223,607} : Finset ℕ), x = 8371401045 := by decide
  rw [e1,e2] at h
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- Exact small-parent sieve. If a supplied prime is 1 mod 4 and every prime
factor of its successor is below 2100, only 37633 survives. -/
theorem small_parent_sieve {t : Fin 1100221} {p : ℕ} (hs : Supplied t p)
    (res : p % 4 ≠ 3) (small : parent p < 2100) : p = 37633 := by
  classical
  obtain ⟨n,S,hn,spec,hNS,large,h3,h5,h7,h19,h31,h223,h607,n61,n1213,
    mem,p2,ps,z,zS,supplies⟩ := read_source hs
  have pp := Nat.prime_of_mem_primeFactors mem
  have pd := Nat.dvd_of_mem_primeFactors mem
  have unit (q : ℕ) (hq : q.Prime) (odd : q ≠ 2) (d : q ∣ n) (lo : q < 2100) :=
    exponent_one hn.2.ne' spec hq odd d (big_notMem large lo)
  have div3 := component hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩)
  rw [unit 3 Nat.prime_three (by decide) h3 (by decide)] at div3
  norm_num at div3
  have two : 2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) div3
  obtain ⟨K,K',P,hP,hK,hKK,_,E,hmem⟩ := setup7 hn spec two
  obtain ⟨child,_,unique,_,_,_,_,_⟩ := facts hP hK E
  have pP := (hmem p).mpr ⟨pp,p2,pd,ps⟩
  have core (q : ℕ) (hq : q.Prime) (odd : q ≠ 2) (d : q ∣ n) (lo : q < 2100) :=
    (hmem q).mpr ⟨hq,odd,d,big_notMem large lo⟩
  have m3 := core 3 (by decide) (by decide) h3 (by decide)
  have m5 := core 5 (by decide) (by decide) h5 (by decide)
  have m7 := core 7 (by decide) (by decide) h7 (by decide)
  have m19 := core 19 (by decide) (by decide) h19 (by decide)
  have m31 := core 31 (by decide) (by decide) h31 (by decide)
  have m223 := core 223 (by norm_num) (by decide) h223 (by decide)
  have m607 := core 607 (by norm_num) (by decide) h607 (by decide)
  have ne5 : p ≠ 5 := by
    rintro rfl
    have zm := (spec z).mp zS
    have zd := (dvd_pow_self z (by decide : 2 ≠ 0)).trans zm.2.2
    have sub : ({z,19} : Finset ℕ) ⊆ n.primeFactors := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Nat.mem_primeFactors.mpr ⟨zm.1,zd,hn.2.ne'⟩,
        Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩⟩
    have zbig := large z zS
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
    rw [Finset.prod_pair (ne_of_gt (lt_of_lt_of_le (by decide : 19<2100) zbig)),unit 19 (by decide) (by decide) h19 (by decide),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at both
    have sq := (Nat.mul_dvd_mul supplies (by decide : 5 ∣ 1+19^1)).trans both
    exact (big_notMem large (by decide : 5 < 2100))
      ((spec 5).mpr ⟨by decide,by decide,(by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left sq⟩)
  let A : Finset ℕ := {3,5,7,19,31,223,607}
  have sub : A ⊆ P := by
    intro q hq
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact m223
    · exact m607
  have limited {q : ℕ} (mq : q ∈ P) (lo : q < 2100) : q ∈ A := by
    by_contra outside
    have h := S_abund hP (K_pos hNS hK) hKK E (Finset.insert_subset mq sub)
    rw [Finset.prod_insert outside,Finset.prod_insert outside] at h
    exact core_gap lo h
  have cap {q : ℕ} (hq : q ∈ (p+1).primeFactors) : q < 2100 :=
    (Finset.le_sup (f := id) hq).trans_lt small
  have cover : (p+1).primeFactors ⊆ ({2,31,223,607} : Finset ℕ) := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have d := Nat.dvd_of_mem_primeFactors hq
    by_cases q2 : q=2
    · simp [q2]
    have nq := big_notMem large (cap hq)
    have inside := limited (child q qp q2 nq p pP d) (cap hq)
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with rfl|rfl|rfl|rfl|e|e|e
    · exact (ne5 (unique 3 qp q2 nq p pP 5 m5 d (by decide))).elim
    · have eq := unique 5 qp q2 nq p pP 19 m19 d (by decide)
      exact (res (by rw [eq])).elim
    · have eq := unique 7 qp q2 nq p pP 223 m223 d (by decide)
      exact (res (by rw [eq])).elim
    · have eq := unique 19 qp q2 nq p pP 607 m607 d (by decide)
      exact (res (by rw [eq])).elim
    all_goals simp [e]
  have sqfree : Squarefree (p+1) := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp sq
    have qd : q ∣ p+1 := (dvd_mul_right q q).trans sq
    have low := cap (Nat.mem_primeFactors.mpr ⟨qp,qd,Nat.succ_ne_zero p⟩)
    have v := (qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp
      (show q^2 ∣ p+1 by simpa [pow_two] using sq)
    rcases repeated_first_step hs qp v with h|h
    · exact res h.2
    · exact low.not_ge h)
  have enum : ∀ U ∈ ({2,31,223,607} : Finset ℕ).powerset,
      let x := (∏ q ∈ U, q)-1
      x ≠ 1 → (∀ q ∈ ({2,5,11,163} : Finset ℕ), q ∣ x → q = x) →
      x % 4 ≠ 3 → x ≠ 61 → x ≠ 1213 → x = 37633 := by decide
  have result := enum _ (Finset.mem_powerset.mpr cover)
  rw [Nat.prod_primeFactors_of_squarefree sqfree] at result
  simp only [Nat.add_sub_cancel] at result
  apply result pp.ne_one _ res (fun eq => n61 (eq ▸ pd)) (fun eq => n1213 (eq ▸ pd))
  intro q hq hd
  have ne : q ≠ 1 := by
    rintro rfl
    exact (by decide : 1 ∉ ({2,5,11,163} : Finset ℕ)) hq
  exact ((Nat.dvd_prime pp).mp hd).resolve_left ne

/-- All supplied primes except the case already settled by the small-parent sieve. -/
private def Seed (t : Fin 1100221) (p : ℕ) : Prop :=
  Supplied t p ∧ (p % 4 = 3 ∨ 2100 ≤ parent p)

/-- Vertices on largest-prime-factor descents from supplied primes, including endpoints. -/
private def Observed (t : Fin 1100221) (p : ℕ) : Prop :=
  ∃ s, Seed t s ∧ Relation.ReflTransGen Down s p

/-- At a strict rise over a fixed parent r, bound each individual repeated prime
multiplicity in p+1. The bound may depend on both r and the prime q. -/
def H1 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  let down := fun p r => Nat.Prime p ∧ p≠2 ∧ L p=r
  ∀ (t : Fin 1100221) (r q : ℕ), q.Prime → q≤r → ∃ E : ℕ, ∀ p : ℕ,
    (∃ s, (supplied t s ∧ (s%4=3 ∨ 2100≤L s)) ∧ Relation.ReflTransGen down s p) →
    down p r → d r < d p → 2 ≤ (p+1).factorization q →
    (¬ supplied t p ∨ (q=2 ∧ p%4=3) ∨ 2100≤q) → (p+1).factorization q ≤ E

/-- Uniform bound on strict cofactor rises along a seed path, counted from the root. -/
def H2 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ p : ℕ, supplied t p ∧ (p%4=3 ∨ 2100≤L p) →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if d (L x) < d x then 1 else 0)) → f p ≤ K

theorem finite_children (h : H1) (t : Fin 1100221) (r : ℕ) :
    ∃ b : ℕ, ∀ p : ℕ, Observed t p → Down p r → p ≤ b := by
  classical
  let E := fun q : ℕ => if hq : q.Prime ∧ q ≤ r then
    max 1 (h t r q hq.1 hq.2).choose else 1
  let F := fun q : ℕ => max 1 q ^ E q
  refine ⟨max (cofactor r*r) (∏ q ∈ Finset.range (r+1), F q), ?_⟩
  intro p seen d
  by_cases rise : cofactor r < cofactor p
  · apply le_trans _ (le_max_right ..)
    have inside : (p+1).primeFactors ⊆ Finset.range (r+1) := by
      intro q hq
      have le := Finset.le_sup (f := id) hq
      change q ≤ parent p at le
      rw [d.2.2] at le
      exact Finset.mem_range.mpr (by omega)
    calc
      p ≤ p+1 := by omega
      _ = ∏ q ∈ (p+1).primeFactors, q ^ (p+1).factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero _)
      _ ≤ ∏ q ∈ (p+1).primeFactors, F q := by
        apply Finset.prod_le_prod'
        intro q hq
        have qp := Nat.prime_of_mem_primeFactors hq
        have qr : q ≤ r := by have := Finset.mem_range.mp (inside hq); omega
        have e : (p+1).factorization q ≤ E q := by
          simp only [E,dif_pos (show q.Prime ∧ q ≤ r from ⟨qp,qr⟩)]
          by_cases rep : 2 ≤ (p+1).factorization q
          · have eligible : ¬ Supplied t p ∨ (q=2 ∧ p%4=3) ∨ 2100 ≤ q := by
              by_cases hs : Supplied t p
              · exact Or.inr (repeated_first_step hs qp rep)
              · exact Or.inl hs
            exact ((h t r q qp qr).choose_spec p seen d rise rep eligible).trans (le_max_right ..)
          · exact (show (p+1).factorization q ≤ 1 by omega).trans (le_max_left ..)
        exact (Nat.pow_le_pow_right qp.pos e).trans (Nat.pow_le_pow_left (le_max_right 1 q) _)
      _ ≤ ∏ q ∈ Finset.range (r+1), F q :=
        Finset.prod_le_prod_of_subset_of_one_le' inside (fun q _ _ =>
          Nat.one_le_pow _ _ (show 0 < max 1 q from lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)))
  · have le := Nat.mul_le_mul_right r (Nat.le_of_not_gt rise)
    rw [split d] at le
    exact (Nat.le_of_succ_le le).trans (le_max_left ..)

private def Edge (t : Fin 1100221) (K p r : ℕ) : Prop :=
  Observed t p ∧ Down p r ∧ rises p ≤ K

private lemma count_eq {p r : ℕ} (d : Down p r) :
    rises p = rises r + (if cofactor r < cofactor p then 1 else 0) := by
  rw [rises, dif_pos ⟨d.1,d.2.1⟩,d.2.2]

private theorem edge_wf (t : Fin 1100221) (K : ℕ) : WellFounded (Edge t K) := by
  apply Subrelation.wf (r := InvImage (Prod.Lex (· < ·) Flat) (fun p => (K-rises p,p)))
    _ (InvImage.wf _ (Nat.lt_wfRel.wf.prod_lex flat_wf))
  intro p r edge
  obtain ⟨_,d,le⟩ := edge
  have eq := count_eq d
  change Prod.Lex _ _ (K-rises p,p) (K-rises r,r)
  by_cases rise : cofactor r < cofactor p
  · rw [if_pos rise] at eq
    exact Prod.Lex.left _ _ (by omega)
  · simp only [if_neg rise,Nat.add_zero] at eq
    rw [eq]
    exact Prod.Lex.right _ ⟨d, Nat.le_of_not_gt rise⟩

private theorem tree_bound (one : H1) (t : Fin 1100221) (K r : ℕ) :
    ∃ b : ℕ, ∀ p, Relation.ReflTransGen (Edge t K) p r → p ≤ b := by
  classical
  induction r using (edge_wf t K).induction with
  | h r ih =>
    obtain ⟨C,hC⟩ := finite_children one t r
    let B := fun p => if e : Edge t K p r then (ih p e).choose else 0
    refine ⟨max r ((Finset.range (C+1)).sup B), fun p path => ?_⟩
    cases path with
    | refl => exact le_max_left .. 
    | tail path e =>
      have inRange := Finset.mem_range.mpr (Nat.lt_succ_of_le (hC _ e.1 e.2.1))
      have le := Finset.le_sup (f := B) inRange
      simp only [B,dif_pos e] at le
      exact ((ih _ e).choose_spec _ path).trans (le.trans (le_max_right ..))

private lemma to_root {t : Fin 1100221} {K : ℕ} (p : ℕ) (pp : p.Prime)
    (seen : Observed t p) (le : rises p ≤ K) : Relation.ReflTransGen (Edge t K) p 2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases two : p=2
    · subst p; exact .refl
    have d : Down p (parent p) := ⟨pp,two,rfl⟩
    obtain ⟨pr,_,lt⟩ := parent_spec pp two
    obtain ⟨s,hs,path⟩ := seen
    have cnt := count_eq d
    exact .head ⟨⟨s,hs,path⟩,d,le⟩
      (ih _ lt pr ⟨s,hs,path.tail d⟩ (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3.H2 := by
  intro one two t
  obtain ⟨K,hK⟩ := two t
  obtain ⟨B,hB⟩ := tree_bound one t K 2
  refine ⟨max B 37633,?_⟩
  intro n hn sq S spec large weight four three five seven nineteen ext sixteen residue
    thirtyone small h607 h223 n433 n991 n1213 n1783 n3967 ht card p hp odd simple supplied
  have hs : Supplied t p := ⟨n,S,hn,sq,spec,large,weight,four,three,five,seven,nineteen,
    ext,sixteen,residue,thirtyone,small,h607,h223,n433,n991,n1213,n1783,n3967,ht,card,
    hp,odd,simple,supplied⟩
  by_cases cases : p % 4 = 3 ∨ 2100 ≤ parent p
  · have seed : Seed t p := ⟨hs,cases⟩
    exact (hB p (to_root p (Nat.prime_of_mem_primeFactors hp) ⟨p,seed,.refl⟩ (hK p seed rises (by rw [rises]; simp) (fun x xp x2 => count_eq ⟨xp,x2,rfl⟩)))).trans
      (le_max_left ..)
  · push Not at cases
    rw [small_parent_sieve hs cases.1 cases.2]
    exact le_max_right ..

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1
