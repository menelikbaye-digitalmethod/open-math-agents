import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2

/-!
Associate to each counted Mersenne prime r the closed interval from r to its
unique parent p. A greedy choice of the least right endpoint covers all the
intervals by cuts, one cut per disjoint interval selected. A later leaf t in
this disjoint family satisfies 1+t ≥ 2(1+r)^2, because p+1 is divisible by
2rs with an odd sibling s ≥ r+2. Charging the leaves and their distinct
parents to the binary budget gives 3·2^m ≤ a+4 for m disjoint intervals.

The other hypothesis measures a single cut by divisibility. In the balance
product, keep the entire row for every parent below the cut or with even
valuation. In each remaining row retain only its largest simple child, using
1 for an empty row. Multiply these retained factors by the core source. A
simple Mersenne prime r up to the cut fails to divide this product exactly
when its interval crosses the cut. Each simple prime occurs just once in
the full balance product.

The fixed-prime valuation argument follows @KoaOkano's PR #42311 and
@MacChan1203's parent reduction #58527. The fork size estimate was observed
by @Katsurado in desk note 300917. The binary budget follows @CBaquero,
PR #43411. The interval selection uses the greedy proof of Gallai’s interval
piercing theorem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2_H2_R1

open scoped Classical

/-- Bound separated forks. In increasing leaf order each previous parent is
below the next leaf, and the next binary exponent is at least twice the
previous exponent plus one. The size is already logarithmically bounded in a. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ D ⊆ S, (∀ r ∈ D, ordCompl[2] (1+r) = 1 ∧
        ∃ p ∈ S, (1+p).factorization 2 % 2 = 1 ∧ r ∣ 1+p ∧
          (∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
          ∀ t ∈ D, r < t → p < t ∧ 2*(1+r)^2 ≤ 1+t) →
        3*2^D.card ≤ a+4 → D.card ≤ K

/-- Bound the Mersenne primes up to one cutoff missing from the product
that retains the largest simple child in each upper odd-valuation row. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ x : ℕ,
        let L := fun p => (insert 1 (S.filter (fun s => s ∣ 1+p))).max'
          (Finset.insert_nonempty _ _)
        let Q := u * ∏ p ∈ S,
          (if x ≤ p ∧ (1+p).factorization 2 % 2 = 1 then L p else 1+p)
        (S.filter (fun r => r ≤ x ∧ ordCompl[2] (1+r) = 1 ∧ ¬ r ∣ Q)).card ≤ K

/-- Greedily select disjoint closed intervals by their least right endpoint. -/
theorem select_intervals (A : Finset ℕ) (P : ℕ → ℕ) (W : ℕ)
    (hP : ∀ r ∈ A, r ≤ P r)
    (hW : ∀ x, (A.filter (fun r => r ≤ x ∧ x ≤ P r)).card ≤ W) :
    ∃ D ⊆ A, (∀ r ∈ D, ∀ t ∈ D, r < t → P r < t) ∧ A.card ≤ W*D.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hz | hn
    · subst A
      exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨r, hr, hmin⟩ := A.exists_min_image P hn
    let B := A.filter (fun t => P r < t)
    have sub : B ⊆ A := Finset.filter_subset _ _
    have rB : r ∉ B := fun h => (Finset.mem_filter.mp h).2.not_ge (hP r hr)
    have strict : B ⊂ A := (Finset.ssubset_iff_of_subset sub).2 ⟨r, hr, rB⟩
    have widthB (x : ℕ) : (B.filter (fun t => t ≤ x ∧ x ≤ P t)).card ≤ W :=
      (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hW x)
    obtain ⟨D, hD, hsep, hsize⟩ := ih B strict (fun t ht => hP t (sub ht)) widthB
    have after (t : ℕ) (ht : t ∈ D) : P r < t := (Finset.mem_filter.mp (hD ht)).2
    have rD : r ∉ D := fun h => rB (hD h)
    refine ⟨insert r D, Finset.insert_subset hr (hD.trans sub), ?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases Finset.mem_insert.mp hj with eq | hj
        · omega
        · exact after j hj
      · rcases Finset.mem_insert.mp hj with ej | hj
        · have hi' := after i hi
          have hr' := hP r hr
          omega
        · exact hsep i hi j hj hij
    · let C := A.filter (fun t => t ≤ P r ∧ P r ≤ P t)
      have cover : A ⊆ C ∪ B := by
        intro t ht
        by_cases h : t ≤ P r
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h, hmin t ht⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega⟩)
      calc
        A.card ≤ C.card+B.card := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        _ ≤ W+W*D.card := Nat.add_le_add (hW (P r)) hsize
        _ = W*(insert r D).card := by rw [Finset.card_insert_of_notMem rD, Nat.mul_add]; omega

/-- A separated pair of forks forces a gap between the two leaf sizes. -/
theorem fork_spacing {r s p t : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr2 : 2 < r) (hrs : r < s) (hp : Odd p) (ht : Odd t)
    (hpt : p < t) (hrd : r ∣ 1+p) (hsd : s ∣ 1+p) :
    2*(1+r)^2 ≤ 1+t := by
  have hro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hso := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega))
  have hpo := Nat.odd_iff.mp hp
  have hto := Nat.odd_iff.mp ht
  have hc := (Nat.coprime_primes hr hs).mpr hrs.ne
  have hc2 : Nat.Coprime 2 (r*s) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hr).mpr (by omega),
      (Nat.coprime_primes Nat.prime_two hs).mpr (by omega)⟩
  have hdiv := hc2.mul_dvd_of_dvd_of_dvd (show 2 ∣ 1+p by omega)
    (hc.mul_dvd_of_dvd_of_dvd hrd hsd)
  have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hdiv
  have hgap := Nat.mul_le_mul_left (2*r) (show r+2 ≤ s by omega)
  have hp_gap : p+2 ≤ t := by omega
  nlinarith

/-- A simple prime is supplied at most once by the core source and all rows. -/
theorem supply_budget {b u r : ℕ} {S : Finset ℕ} (hb : b ≠ 0) (hu : u ≠ 0)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) (hr : r ∈ S) (h2 : r ≠ 2)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p)) :
    u.factorization r + (S.filter (fun p => r ∣ 1+p)).card ≤ 1 := by
  classical
  have hn : ∀ p : ℕ, 1+p ≠ 0 := fun p => by omega
  have hsp : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q h => (hp q h).1.pos
  have hrp := (hp r hr).1
  have hcore : ¬r ∣ 2*b := fun h =>
    ((hrp.dvd_mul.mp h).elim (fun d => h2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp d))
      (hp r hr).2)
  have he := congrArg (fun n : ℕ => n.factorization r) bal
  change (u * ∏ p ∈ S, (1+p)).factorization r = ((2*b) * ∏ p ∈ S, p).factorization r at he
  rw [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr (fun p _ => hn p)), Finsupp.add_apply,
    Nat.factorization_prod (fun p _ => hn p), Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero (by decide) hb) hsp.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hcore,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val (fun q h => (hp q h).1),
    if_pos hr, zero_add] at he
  calc
    u.factorization r + (S.filter (fun p => r ∣ 1+p)).card ≤
        u.factorization r + ∑ p ∈ S, (1+p).factorization r := by
      apply Nat.add_le_add_left
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro p _
      split_ifs with hd
      · exact hrp.factorization_pos_of_dvd (hn p) hd
      · exact Nat.zero_le _
    _ = 1 := he

/-- At one cutoff divisibility in the retained product detects precisely the
absence of a crossing fork. The seed and the other parents cannot also pay r. -/
theorem cut_iff {b u r x : ℕ} {S : Finset ℕ} (hb : b ≠ 0) (hu : u ≠ 0)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) (hr : r ∈ S) (h2 : r ≠ 2)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p)) :
    let L := fun p => (insert 1 (S.filter (fun s => s ∣ 1+p))).max' (Finset.insert_nonempty _ _)
    let Q := u * ∏ p ∈ S, (if x ≤ p ∧ (1+p).factorization 2 % 2 = 1 then L p else 1+p)
    (¬ r ∣ Q) ↔ ∃ p ∈ S, x ≤ p ∧ (1+p).factorization 2 % 2 = 1 ∧
      r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p := by
  classical
  let C := fun p => insert 1 (S.filter (fun s => s ∣ 1+p))
  let L := fun p => (C p).max' (Finset.insert_nonempty _ _)
  let row := fun p => if x ≤ p ∧ (1+p).factorization 2 % 2 = 1 then L p else 1+p
  change (¬ r ∣ u * ∏ p ∈ S, row p) ↔ _
  have pr := (hp r hr).1
  have max_mem (p : ℕ) : L p = 1 ∨ L p ∈ S ∧ L p ∣ 1+p := by
    have h : L p ∈ C p := (C p).max'_mem _
    simpa only [C, Finset.mem_insert, Finset.mem_filter] using h
  have max_ge {p q : ℕ} (hq : q ∈ S) (hd : q ∣ 1+p) : q ≤ L p :=
    (C p).le_max' q (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,hd⟩))
  have retained_dvd (p : ℕ) : row p ∣ 1+p := by
    dsimp only [row]
    split_ifs
    · rcases max_mem p with e | ⟨_,h⟩
      · rw [e]; exact one_dvd _
      · exact h
    · exact dvd_refl _
  have inprod {p : ℕ} (h : p ∈ S) (d : r ∣ row p) : r ∣ u * ∏ q ∈ S, row q :=
    dvd_mul_of_dvd_right (d.trans (Finset.dvd_prod_of_mem row h)) _
  constructor
  · intro miss
    have hd : r ∣ u * ∏ p ∈ S, (1+p) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hr) _
    have hns : ¬r ∣ u := fun h => miss (dvd_mul_of_dvd_left h _)
    obtain ⟨p, hpS, hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp ((pr.dvd_mul.mp hd).resolve_left hns)
    have eligible : x ≤ p ∧ (1+p).factorization 2 % 2 = 1 := by
      by_contra h
      exact miss (inprod hpS (by simpa [row, h] using hd))
    have hm := max_ge hr hd
    have hne : r ≠ L p := by
      intro e
      exact miss (inprod hpS (by simp [row, eligible, e]))
    rcases max_mem p with one | ⟨hmS,hmd⟩
    · have := pr.two_le
      omega
    · exact ⟨p,hpS,eligible.1,eligible.2,hd,L p,hmS,by omega,hmd⟩
  · rintro ⟨p,hpS,hxp,ho,hd,s,hs,hrs,hsd⟩ h
    have budget := supply_budget hb hu hp hr h2 bal
    let F := S.filter (fun j => r ∣ 1+j)
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hpS,hd⟩
    have pos : 0 < F.card := Finset.card_pos.mpr ⟨p,hpF⟩
    change u.factorization r + F.card ≤ 1 at budget
    rcases pr.dvd_mul.mp h with seed | shifts
    · have := pr.factorization_pos_of_dvd hu seed
      omega
    obtain ⟨q,hq,dq⟩ := (pr.prime.dvd_finsetProd_iff _).mp shifts
    have hqF : q ∈ F := Finset.mem_filter.mpr ⟨hq,dq.trans (retained_dvd q)⟩
    have eq := Finset.card_le_one_iff.mp (show F.card ≤ 1 by omega) hqF hpF
    subst q
    have dL : r ∣ L p := by simpa [row, hxp, ho] using dq
    have hsL := max_ge hs hsd
    rcases max_mem p with one | ⟨hmS,_⟩
    · exact pr.not_dvd_one (one ▸ dL)
    · have eq := (Nat.prime_dvd_prime_iff_eq pr (hp _ hmS).1).mp dL
      omega

/-- The minimum weight doubles after deleting the smallest selected leaf. -/
theorem doubling_sum (D : Finset ℕ) (w : ℕ → ℕ) (B : ℕ)
    (base : ∀ i ∈ D, B ≤ w i)
    (double : ∀ i ∈ D, ∀ j ∈ D, i < j → 2*w i ≤ w j) :
    B*2^D.card ≤ B + ∑ i ∈ D, w i := by
  classical
  induction D using Finset.strongInductionOn generalizing B with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with hz | hn
    · subst D; simp
    let r := D.min' hn
    have hr : r ∈ D := D.min'_mem hn
    have h := ih (D.erase r) (Finset.erase_ssubset hr) (2*B) (by
      intro t ht
      obtain ⟨hne,htD⟩ := Finset.mem_erase.mp ht
      have hle : r ≤ t := D.min'_le _ htD
      exact (Nat.mul_le_mul_left 2 (base r hr)).trans (double r hr t htD (by omega)))
      (fun i hi j hj => double i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
    have hcard := Finset.card_erase_add_one hr
    have hsum := Finset.sum_erase_add D w hr
    have hbase := base r hr
    rw [← hcard, pow_succ, show B*(2^(D.erase r).card*2) = (2*B)*2^(D.erase r).card by ring]
    omega

/-- Distinct parents above a disjoint family pay a further unit each.
Charging these units together with the leaf exponents gives the stated
exponential lower bound on the total valuation. -/
theorem separated_cost {D S : Finset ℕ} {a : ℕ} (P w : ℕ → ℕ)
    (sub : D ⊆ S) (par : ∀ r ∈ D, P r ∈ S) (extends_ : ∀ r ∈ D, r < P r)
    (sep : ∀ r ∈ D, ∀ t ∈ D, r < t → P r < t)
    (base : ∀ r ∈ D, 3 ≤ 1+w r)
    (double : ∀ r ∈ D, ∀ t ∈ D, r < t → 2*(1+w r) ≤ 1+w t)
    (parentCost : ∀ r ∈ D, 1 ≤ w (P r)) (budget : ∑ t ∈ S, w t ≤ a+1) :
    3*2^D.card ≤ a+4 := by
  classical
  have inj : Set.InjOn P D := by
    intro r hr t ht eq
    rcases lt_trichotomy r t with less | same | more
    · have h := sep r hr t ht less
      have h' := extends_ t ht
      omega
    · exact same
    · have h := sep t ht r hr more
      have h' := extends_ r hr
      omega
  have dis : Disjoint D (D.image P) := by
    apply Finset.disjoint_left.mpr
    intro t ht h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact (lt_irrefl (P r)) (sep r hr _ ht (extends_ r hr))
  have union_sub : D ∪ D.image P ⊆ S :=
    Finset.union_subset sub (by
      intro t ht
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
      exact par r hr)
  have pay : (∑ r ∈ D, (1+w r)) ≤ ∑ t ∈ D ∪ D.image P, w t := by
    rw [Finset.sum_union dis, Finset.sum_image inj, Finset.sum_add_distrib, Nat.add_comm]
    apply Nat.add_le_add_left
    exact Finset.sum_le_sum parentCost
  have total := (pay.trans (Finset.sum_le_sum_of_subset union_sub)).trans budget
  have lower := doubling_sum D (fun r => 1+w r) 3 base double
  omega

/-- The binary valuation budget, in the form used by @CBaquero in PR #43411. -/
theorem binary_budget {a c u : ℕ} {S : Finset ℕ} (hc : Odd c) (hu : u ≠ 0)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : u*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (∑ p ∈ S, (1+p).factorization 2) ≤ a+1 := by
  have p0 : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos fun p h => (hp p h).1.pos).ne'
  have y0 : (∏ p ∈ S, (1+p)) ≠ 0 := (Finset.prod_pos fun p _ => by omega).ne'
  have hodd : Odd (∏ p ∈ S, p) := S.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide)
    fun p h => (hp p h).1.odd_of_ne_two (hp p h).2
  have hz {n : ℕ} (h : Odd n) : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)
  have e := congrArg (fun n : ℕ => n.factorization 2) bal
  rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ring] at e
  simp only [Nat.factorization_mul hu y0,
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hc.pos.ne') p0,
    Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hc.pos.ne',
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, hz hc, hz hodd,
    Nat.factorization_prod (fun p (_ : p ∈ S) => (by omega : 1+p ≠ 0)), Finsupp.finsetSum_apply] at e
  omega

/-- Each of the two bounds is necessary, with the same constant as the
original fork count. -/
theorem necessary
    (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2.H2) : H1 ∧ H2 := by
  classical
  constructor
  · intro c hc powerful
    obtain ⟨K,hK⟩ := bound c hc powerful
    refine ⟨K, ?_⟩
    intro a S
    dsimp only
    intro ha hcard hI hp bal D hDS forks _
    refine (Finset.card_le_card ?_).trans (hK a S ha hcard hI hp bal)
    intro r hr
    obtain ⟨hm,p,hpS,ho,hd,hs,_⟩ := forks r hr
    exact Finset.mem_filter.mpr ⟨hDS hr,⟨p,hpS,ho,hd,hs⟩,hm⟩
  · intro c hc powerful
    obtain ⟨K,hK⟩ := bound c hc powerful
    refine ⟨K, ?_⟩
    intro a S
    dsimp only
    intro ha hcard hI hp bal x
    have hb : 2^a*c ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne'
    have hu : 0 < ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) :=
      Finset.prod_pos fun _ _ => by positivity
    refine (Finset.card_le_card ?_).trans (hK a S ha hcard hI hp bal)
    intro r hr
    obtain ⟨hrS,_,hm,miss⟩ := Finset.mem_filter.mp hr
    have hl := (Finset.mem_Icc.mp (hI hrS)).1
    obtain ⟨p,hpS,_,ho,hd,hs⟩ := (cut_iff (x := x) hb hu.ne' hp hrS (by omega) bal).1 miss
    exact Finset.mem_filter.mpr ⟨hrS,⟨p,hpS,ho,hd,hs⟩,hm⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2.H2 := by
  classical
  intro separated cuts c hc powerful
  obtain ⟨K,hK⟩ := separated c hc powerful
  obtain ⟨W,hW⟩ := cuts c hc powerful
  refine ⟨W*K, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hp bal
  let A := S.filter (fun r =>
    (∃ p ∈ S, (1+p).factorization 2 % 2 = 1 ∧ r ∣ 1+p ∧
      ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ ordCompl[2] (1+r) = 1)
  change A.card ≤ W*K
  have witness (r : ℕ) (hr : r ∈ A) :
      ∃ p ∈ S, (1+p).factorization 2 % 2 = 1 ∧ r ∣ 1+p ∧
        ∃ s ∈ S, r < s ∧ s ∣ 1+p := (Finset.mem_filter.mp hr).2.1
  let P := fun r => if h : r ∈ A then Classical.choose (witness r h) else r
  have parent (r : ℕ) (hr : r ∈ A) : P r ∈ S ∧ (1+P r).factorization 2 % 2 = 1 ∧
      r ∣ 1+P r ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+P r := by
    simpa only [P, dif_pos hr] using Classical.choose_spec (witness r hr)
  have interval (r : ℕ) (hr : r ∈ A) : r ≤ P r := by
    obtain ⟨_,_,_,s,_,hrs,hsd⟩ := parent r hr
    have := Nat.le_of_dvd (by omega : 0 < 1+P r) hsd
    omega
  have hb : 2^a*c ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne'
  have hu : 0 < ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) :=
    Finset.prod_pos fun _ _ => by positivity
  have lower {r : ℕ} (hr : r ∈ S) : 2 < r := (Finset.mem_Icc.mp (hI hr)).1
  have oddS {r : ℕ} (hr : r ∈ S) : Odd r :=
    (hp r hr).1.odd_of_ne_two (ne_of_gt (lower hr))
  have width (x : ℕ) : (A.filter (fun r => r ≤ x ∧ x ≤ P r)).card ≤ W := by
    refine (Finset.card_le_card ?_).trans (hW a S ha hcard hI hp bal x)
    intro r hr
    obtain ⟨hrA,hrx,hxp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS,_,hm⟩ := Finset.mem_filter.mp hrA
    obtain ⟨hpS,ho,hd,hs⟩ := parent r hrA
    exact Finset.mem_filter.mpr ⟨hrS,hrx,hm,
      (cut_iff (x := x) hb hu.ne' hp hrS (ne_of_gt (lower hrS)) bal).2 ⟨P r,hpS,hxp,ho,hd,hs⟩⟩
  obtain ⟨D,hDA,disjoint,size⟩ := select_intervals A P W interval width
  have hDS : D ⊆ S := hDA.trans (Finset.filter_subset _ _)
  have extends_ (r : ℕ) (hr : r ∈ D) : r < P r := by
    obtain ⟨hpS,_,_,s,hs,hrs,hsd⟩ := parent r (hDA hr)
    have := Nat.le_of_dvd (by omega : 0 < 1+P r) hsd
    have := Nat.odd_iff.mp (oddS hpS)
    have := Nat.odd_iff.mp (oddS hs)
    omega
  have gap (r : ℕ) (hr : r ∈ D) (t : ℕ) (ht : t ∈ D) (hrt : r < t) :
      2*(1+r)^2 ≤ 1+t := by
    obtain ⟨hpS,_,hd,s,hs,hrs,hsd⟩ := parent r (hDA hr)
    exact fork_spacing (hp r (hDS hr)).1 (hp s hs).1 (lower (hDS hr)) hrs
      (oddS hpS) (oddS (hDS ht)) (disjoint r hr t ht hrt) hd hsd
  let k := fun r : ℕ => (1+r).factorization 2
  have power (r : ℕ) (hr : r ∈ D) : 2^(k r) = 1+r := by
    have h : 2^(k r) * ordCompl[2] (1+r) = 1+r := Nat.ordProj_mul_ordCompl_eq_self _ _
    rwa [(Finset.mem_filter.mp (hDA hr)).2.2, mul_one] at h
  have cost : 3*2^D.card ≤ a+4 := by
    apply separated_cost P k hDS (fun r hr => (parent r (hDA hr)).1) extends_ disjoint
    · intro r hr
      have h : 2^2 ≤ 2^(k r) := by
        rw [power r hr]
        have := lower (hDS hr)
        omega
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
      omega
    · intro r hr t ht hrt
      have h : 2^(2*k r+1) ≤ 2^(k t) := by
        rw [pow_succ, Nat.mul_comm 2 (k r), pow_mul, power r hr, power t ht, Nat.mul_comm]
        exact gap r hr t ht hrt
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
      omega
    · intro r hr
      have ho : k (P r) % 2 = 1 := (parent r (hDA hr)).2.1
      omega
    · exact binary_budget hc hu.ne' (fun p h => ⟨(hp p h).1, ne_of_gt (lower h)⟩) bal
  apply size.trans (Nat.mul_le_mul_left W (hK a S ha hcard hI hp bal D hDS ?_ cost))
  intro r hr
  obtain ⟨hpS,ho,hd,hs⟩ := parent r (hDA hr)
  exact ⟨(Finset.mem_filter.mp (hDA hr)).2.2, P r, hpS,ho,hd,hs,
    fun t ht hrt => ⟨disjoint r hr t ht hrt, gap r hr t ht hrt⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2_H2_R1
