import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3

/-!
For a fixed odd core c, let D be the maximum of 2, c, and the product of
1+q^v over the prime powers in c. Above D, the prime divisors of 2^a+1
determine all simple primes in a balanced configuration. The steps of
a path from a smaller prime x to a larger prime y satisfy x ∣ y+1.
Each simple prime has at most one parent in the simple set. If it divides
2^a+1, it has no parent in that set.

Thus every smaller Mersenne child above D with a larger sibling belongs
to exactly one prime divisor t of 2^a+1. Its entire test uses integers
and divisibility below t. The two bounds ask how many such t contribute,
and how many distinct Mersenne children one such t can contribute.
The count above D equals the sum of these disjoint counts. Bounds m and n
on the two quantities give the bound m*n+D+1 on the original count.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1

open scoped Classical

/-- Bound the number of prime divisors of the binary source that contain
at least one large Mersenne fork in their descending prime paths. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
    let D := max 2 (max c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)))
    let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
    ((2^a+1).primeFactors.filter (fun t => (B t).Nonempty)).card ≤ K

/-- Bound the number of distinct large Mersenne fork children below
one prime divisor of the binary source. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
    let D := max 2 (max c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)))
    let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
    ∀ t ∈ (2^a+1).primeFactors, (B t).card ≤ K

theorem trace_increasing {S : Finset ℕ} {D U A : ℕ} (bound : ∀ p ∈ S, p ≤ U)
    (source : ∀ r ∈ S, D < r → r ∣ A ∨ ∃ p ∈ S, r < p ∧ r ∣ 1 + p) :
    ∀ r ∈ S, D < r → ∃ t ∈ S, t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ x < y ∧ x ∣ 1 + y) r t := by
  have claim (m : ℕ) : ∀ r ∈ S, U - r = m → D < r → ∃ t ∈ S, t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ x < y ∧ x ∣ 1 + y) r t := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro r hr hmr hD
      rcases source r hr hD with hroot | ⟨p, hp, hrp, hd⟩
      · exact ⟨r, hr, hroot, .refl⟩
      · have hpu := bound p hp
        obtain ⟨t, ht, hdA, hpath⟩ := ih (U - p) (by omega) p hp rfl (by omega)
        exact ⟨t, ht, hdA, hpath.head ⟨hp,hrp,hd⟩⟩
  exact fun r hr hD => claim (U-r) r hr rfl hD

theorem parent_above {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hr2 : 2 < r)
    (hp2 : 2 < p) (hd : r ∣ 1 + p) : r < p := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hd
  have hor := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hop := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hne : r ≠ p := by
    rintro rfl
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
  omega

theorem prime_in_balance {S : Finset ℕ} {a c t : ℕ} (hc : 0 < c)
    (hS : ∀ p ∈ S, p.Prime) (ht : t.Prime) (ht2 : 2 < t) (htc : c < t)
    (h : t ∣ 2 * (2^a*c) * ∏ p ∈ S, p) : t ∈ S := by
  rcases ht.dvd_mul.mp h with hcore | hsimple
  · rcases ht.dvd_mul.mp hcore with htwo | hb
    · exact False.elim ((by omega : ¬ t ≤ 2) (Nat.le_of_dvd (by decide) htwo))
    · rcases ht.dvd_mul.mp hb with hpow | hodd
      · exact False.elim ((by omega : ¬ t ≤ 2) (Nat.le_of_dvd (by decide) (ht.dvd_of_dvd_pow hpow)))
      · exact False.elim (htc.not_ge (Nat.le_of_dvd hc hodd))
  · obtain ⟨p,hp,hdiv⟩ := (ht.prime.dvd_finsetProd_iff _).mp hsimple
    exact ((Nat.prime_dvd_prime_iff_eq ht (hS p hp)).mp hdiv) ▸ hp

theorem path_le {x y : ℕ} (path : Relation.ReflTransGen
    (fun i j : ℕ => i.Prime ∧ i < j ∧ i ∣ 1+j) x y) : x ≤ y := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans edge.2.1.le

theorem reach_from_root {S : Finset ℕ} {D U A : ℕ}
    (hp : ∀ r ∈ S, r.Prime) (bound : ∀ p ∈ S, p ≤ U)
    (feed : ∀ r ∈ S, D < r → r ∣ A ∨ ∃ p ∈ S, r < p ∧ r ∣ 1+p)
    (root : ∀ t, t.Prime → D < t → t ∣ A → t ∈ S)
    (child : ∀ r p, r.Prime → D < r → p ∈ S → r ∣ 1+p → r ∈ S)
    {r : ℕ} (hD : D < r) :
    r ∈ S ↔ ∃ t, t.Prime ∧ t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) r t := by
  constructor
  · intro hm
    obtain ⟨t,ht,hd,path⟩ := trace_increasing bound feed r hm hD
    refine ⟨t,hp t ht,hd,?_⟩
    clear ht hd
    induction path with
    | refl => exact .refl
    | @tail b c prev edge ih =>
      obtain ⟨hy,hxy,hdiv⟩ := edge
      have hx : b ∈ S := by
        cases prev with
        | refl => exact hm
        | tail _ prior => exact prior.1
      exact ih.tail ⟨hp _ hx,hxy,hdiv⟩
  · rintro ⟨t,ht,hd,path⟩
    have htS := root t ht (lt_of_lt_of_le hD (path_le path)) hd
    have back : ∀ {x y : ℕ}, Relation.ReflTransGen
        (fun i j : ℕ => i.Prime ∧ i < j ∧ i ∣ 1+j) x y → D < x → y ∈ S → x ∈ S := by
      intro x y route
      induction route using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun _ h => h
      | head edge _ ih =>
        intro small mem
        exact child _ _ edge.1 small (ih (small.trans edge.2.1) mem) edge.2.2
    exact back path hD htS

theorem large_prime_iff_binary {a c U D : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : S ⊆ Finset.Icc 3 U) (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hd2 : 2 ≤ D) (hdc : c ≤ D)
    (hdcore : (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ≤ D)
    {r : ℕ} (large : D < r) :
    r ∈ S ↔ ∃ t, t.Prime ∧ t ∣ 2^a + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) r t := by
  have feed := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.feeding_cover ha hc hp hbal
  have pin := fun {t : ℕ} (ht : t.Prime) (gt : D < t) =>
    prime_in_balance (a := a) hc.pos (fun j hj => (hp j hj).1) ht (by omega) (by omega)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at hbal
  apply reach_from_root (fun j hj => (hp j hj).1) (fun p hm => (Finset.mem_Icc.mp (hS hm)).2) _ _ _ large
  · intro j hj hbig
    rcases Finset.mem_union.mp (feed hj) with hs | hbr
    · rcases Finset.mem_union.mp hs with hb | hcore
      · exact Or.inl (Finset.mem_filter.mp hb).2
      · have hpos : 0 < ∏ q ∈ c.primeFactors, (1+q^c.factorization q) :=
          Finset.prod_pos fun _ _ => by omega
        exact False.elim ((hdcore.trans_lt hbig).not_ge (Nat.le_of_dvd hpos (Finset.mem_filter.mp hcore).2))
    · obtain ⟨p,hm,hd⟩ := Finset.mem_biUnion.mp hbr
      have mem := (Finset.mem_filter.mp hm).1
      have dv := (Finset.mem_filter.mp hd).2
      exact Or.inr ⟨p,mem,parent_above (hp j hj).1 (hp p mem).1
        (Finset.mem_Icc.mp (hS hj)).1 (Finset.mem_Icc.mp (hS mem)).1 dv,dv⟩
  · intro t ht gt hd
    apply pin ht gt
    rw [← hbal]
    exact (hd.mul_right _).mul_right _
  · intro j p hj gt hm hd
    apply pin hj gt
    rw [← hbal]
    exact (hd.trans (Finset.dvd_prod_of_mem (fun i : ℕ => 1+i) hm)).mul_left _


theorem binary_fork_iff {S : Finset ℕ} {D A r : ℕ} (hr : D < r)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (mem : ∀ j : ℕ, D < j → (j ∈ S ↔ ∃ t, t.Prime ∧ t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) j t)) :
    (r ∈ S ∧ ∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ↔
    r.Prime ∧ ∃ p s t : ℕ, p.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < p ∧
      r ∣ 1+p ∧ s ∣ 1+p ∧ t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t := by
  constructor
  · rintro ⟨hm,p,hpS,rp,s,hsS,less,sp⟩
    obtain ⟨spm,sl⟩ := hS s hsS
    obtain ⟨ppm,pl⟩ := hS p hpS
    have lt := parent_above spm ppm sl pl sp
    obtain ⟨t,ht,hd,hpath⟩ := (mem p (by omega)).mp hpS
    exact ⟨(hS r hm).1,p,s,t,ppm,spm,ht,less,lt,rp,sp,hd,hpath⟩
  · rintro ⟨rpm,p,s,t,ppm,spm,tpm,rs,sp,rp,sd,td,path⟩
    have hpS := (mem p (by omega)).mpr ⟨t,tpm,td,path⟩
    have hsS := (mem s (by omega)).mpr ⟨t,tpm,td,path.head ⟨spm,sp,sd⟩⟩
    have hrS := (mem r hr).mpr ⟨t,tpm,td,path.head ⟨rpm,rs.trans sp,rp⟩⟩
    exact ⟨hrS,p,hpS,rp,s,hsS,rs,sd⟩

/-- A simple prime has one unit of multiplicity to spend on the binary
source and all the shifted primes together. -/
theorem binary_parent_budget {S : Finset ℕ} {a c g U : ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : S ⊆ Finset.Icc 3 U)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) (hgS : g ∈ S) :
    (2^a+1).factorization g + (S.filter (fun p => g ∣ 1+p)).card ≤ 1 := by
  have pg := (hp g hgS).1
  have gn2 : g ≠ 2 := by have := (Finset.mem_Icc.mp (hS hgS)).1; omega
  have gnc : ¬g ∣ c := fun h => (hp g hgS).2 (dvd_mul_of_dvd_right h _)
  have pr := fun (q : ℕ) (hq : q ∈ S) => (hp q hq).1
  have cpos := hc.pos
  have nn : ∀ p : ℕ, 1+p ≠ 0 := by omega
  have hp0 : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (pr r h).pos)
  have hs : 0 < ∏ p ∈ S, (1+p) := Finset.prod_pos fun r _ => by omega
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hdiv : (2^a+1)*(∏ p ∈ S, (1+p)) ∣ (2*(2^a*c))*(∏ p ∈ S, p) := by
    rw [←hbal, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    exact ⟨C, by dsimp [C]; ac_rfl⟩
  have v := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hdiv g
  rw [Nat.factorization_mul (by positivity) hs.ne', Finsupp.add_apply,
    Nat.factorization_prod (fun r _ => nn r), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hp0.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) cpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne gn2, Finsupp.single_eq_of_ne gn2,
    Nat.factorization_eq_zero_of_not_dvd gnc,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val pr, if_pos hgS] at v
  have lower : (S.filter (fun p => g ∣ 1+p)).card ≤ ∑ p ∈ S, (1+p).factorization g := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro r hr
    split_ifs with h
    · exact pg.factorization_pos_of_dvd (nn r) h
    · exact Nat.zero_le _
  omega

/-- Two paths with deterministic steps that end at a terminal node have
the same endpoint. The invariant on the tails is supplied by the caller. -/
theorem deterministic_terminal {α : Type*} {R : α → α → Prop} {T : α → Prop}
    (det : ∀ {x y z}, R x y → R x z → y = z)
    (terminal : ∀ {x y}, T x → R x y → False)
    {x t u : α} (pt : Relation.ReflTransGen R x t) (pu : Relation.ReflTransGen R x u)
    (ht : T t) (hu : T u) : t = u := by
  induction pt using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases pu using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head step _ _ => exact (terminal ht step).elim
  | @head a b step rest ih =>
    cases pu using Relation.ReflTransGen.head_induction_on with
    | refl => exact (terminal hu step).elim
    | @head _ c other next _ =>
      have eq := det step other
      subst c
      exact ih next

/-- In a balanced configuration each prime above the fixed threshold
reaches at most one prime factor of the binary source. -/
theorem binary_root_unique {S : Finset ℕ} {A D r t u : ℕ} (hA : 0 < A)
    (mem : ∀ j : ℕ, D < j → (j ∈ S ↔ ∃ v, v.Prime ∧ v ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) j v))
    (budget : ∀ g ∈ S, A.factorization g + (S.filter (fun p => g ∣ 1+p)).card ≤ 1)
    (large : D < r) (ht : t.Prime) (hd : t ∣ A)
    (pt : Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) r t)
    (hu : u.Prime) (he : u ∣ A)
    (pu : Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) r u) : t=u := by
  let E := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x ∣ 1+y
  have lift {x v : ℕ} (hv : v.Prime) (hvd : v ∣ A) (h : Relation.ReflTransGen
      (fun i j : ℕ => i.Prime ∧ i < j ∧ i ∣ 1+j) x v) :
      D < x → Relation.ReflTransGen E x v := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => .refl
    | @head x y step rest ih =>
      intro big
      have by' := big.trans step.2.1
      have hxS := (mem x big).mpr ⟨v,hv,hvd,rest.head step⟩
      have hyS := (mem y by').mpr ⟨v,hv,hvd,rest⟩
      exact (ih by').head ⟨hxS,hyS,step.2.2⟩
  apply deterministic_terminal (R := E) (T := fun v : ℕ => v.Prime ∧ v ∣ A) _ _
    (lift ht hd pt large) (lift hu he pu large) ⟨ht,hd⟩ ⟨hu,he⟩
  · intro x y z xy xz
    have h := budget x xy.1
    have h1 : (S.filter (fun p => x ∣ 1+p)).card ≤ 1 := by omega
    exact (Finset.card_le_one.mp h1) y (Finset.mem_filter.mpr xy.2)
      z (Finset.mem_filter.mpr xz.2)
  · intro x y hx xy
    have h := budget x xy.1
    have v := hx.1.factorization_pos_of_dvd hA.ne' hx.2
    have count : 0 < (S.filter (fun p => x ∣ 1+p)).card :=
      Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr xy.2⟩
    omega

/-- The Mersenne forks above D form a disjoint union indexed by those
prime divisors of A that have at least one such fork below them. -/
theorem fork_partition {S : Finset ℕ} {D A : ℕ} (hA : 0 < A)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (mem : ∀ j : ℕ, D < j → (j ∈ S ↔ ∃ t, t.Prime ∧ t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) j t))
    (budget : ∀ g ∈ S, A.factorization g + (S.filter (fun p => g ∣ 1+p)).card ≤ 1) :
    let X := S.filter (fun r => D < r ∧
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ ordCompl[2] (1+r) = 1)
    let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
    let R := A.primeFactors.filter (fun t => (B t).Nonempty)
    X.card = ∑ t ∈ R, (B t).card := by
  intro X B R
  have eqsets : X = R.biUnion B := by
    ext r
    constructor
    · intro hr
      obtain ⟨hrS,large,hb,hm⟩ := Finset.mem_filter.mp hr
      obtain ⟨rp,p,s,t,pp,sp,tp,rs,sl,rdiv,sdiv,td,path⟩ :=
        (binary_fork_iff large hS mem).mp ⟨hrS,hb⟩
      have rt : r ≤ t := (rs.trans sl).le.trans (path_le path)
      have hB : r ∈ B t := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨large,rt⟩,rp,hm,p,s,pp,sp,rs,sl,rdiv,sdiv,path⟩
      have hfac := Nat.mem_primeFactors.mpr ⟨tp,td,hA.ne'⟩
      exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨hfac,r,hB⟩,hB⟩
    · intro hr
      obtain ⟨t,ht,hrB⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨tprime,td,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hI,rp,hm,p,s,pp,sp,rs,sl,rdiv,sdiv,path⟩ := Finset.mem_filter.mp hrB
      have large := (Finset.mem_Ioc.mp hI).1
      obtain ⟨hrS,hb⟩ := (binary_fork_iff large hS mem).mpr
        ⟨rp,p,s,t,pp,sp,tprime,rs,sl,rdiv,sdiv,td,path⟩
      exact Finset.mem_filter.mpr ⟨hrS,large,hb,hm⟩
  have lift {r t : ℕ} (hr : r ∈ B t) : D < r ∧ Relation.ReflTransGen
      (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) r t := by
    obtain ⟨hI,rp,_,_,_,_,_,rs,sl,rd,_,path⟩ := Finset.mem_filter.mp hr
    exact ⟨(Finset.mem_Ioc.mp hI).1,path.head ⟨rp,rs.trans sl,rd⟩⟩
  have disj : (R : Set ℕ).PairwiseDisjoint B := by
    intro t ht u hu ne
    apply Finset.disjoint_left.mpr
    intro r htB huB
    obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp ht).1
    obtain ⟨up,ud,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hu).1
    exact ne (binary_root_unique hA mem budget (lift htB).1 tp td (lift htB).2 up ud (lift huB).2)
  rw [eqsets,Finset.card_biUnion disj]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H1 := by
  intro hRoots hEach c hc hpower
  obtain ⟨m,hm⟩ := hRoots c hc hpower
  obtain ⟨n,hn⟩ := hEach c hc hpower
  let D := max 2 (max c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)))
  refine ⟨m*n+(D+1), ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hp hb
  let A := 2^a+1
  let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
  let R := A.primeFactors.filter (fun t => (B t).Nonempty)
  let F := S.filter (fun r =>
    (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ ordCompl[2] (1+r) = 1)
  let G := S.filter (fun r => D < r ∧
    (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ ordCompl[2] (1+r) = 1)
  have adm : ∃ T : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      4 ≤ T.card ∧ T ⊆ Finset.Icc 3 u ∧ (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ T, (1+p)) = (2*b)*(∏ p ∈ T, p) :=
    ⟨S,hcard,hI,hp,hb⟩
  have roots : R.card ≤ m := hm a ha adm
  have each : ∀ t ∈ A.primeFactors, (B t).card ≤ n := hn a ha adm
  have hapos : 0 < a := by omega
  have aPos : 0 < A := Nat.succ_pos _
  have mem : ∀ j : ℕ, D < j → (j ∈ S ↔ ∃ t, t.Prime ∧ t ∣ A ∧
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) j t) := by
    intro j large
    exact large_prime_iff_binary hapos hc hI hp hb (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) large
  have budget := fun (g : ℕ) (hg : g ∈ S) => binary_parent_budget hapos hc hI hp hb hg
  have partition : G.card = ∑ t ∈ R, (B t).card := fork_partition aPos
    (fun p h => ⟨(hp p h).1,(Finset.mem_Icc.mp (hI h)).1⟩) mem budget
  have sumBound : (∑ t ∈ R, (B t).card) ≤ m*n := calc
    _ ≤ R.card*n := Finset.sum_le_card_nsmul R (fun t => (B t).card) n
      (fun t ht => each t (Finset.mem_filter.mp ht).1)
    _ ≤ m*n := Nat.mul_le_mul_right n roots
  have sub : F ⊆ G ∪ Finset.range (D+1) := by
    intro r hr
    obtain ⟨hrS,hb',hM⟩ := Finset.mem_filter.mp hr
    by_cases large : D < r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS,large,hb',hM⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  change F.card ≤ m*n+(D+1)
  calc
    _ ≤ G.card+(D+1) := by
      simpa using (Finset.card_le_card sub).trans (Finset.card_union_le G (Finset.range (D+1)))
    _ ≤ m*n+(D+1) := Nat.add_le_add_right (partition.trans_le sumBound) _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1
