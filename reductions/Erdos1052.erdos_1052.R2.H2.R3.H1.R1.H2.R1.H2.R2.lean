import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2
-- Credit: @Denyven

/-! Discard the small odd primes through max(3,c) and the vertices whose successors
contain any such prime. At most Ω(c) + twice the number of these primes are exceptional.
A discarded child occurs in only one shift. Every retained shift has squarefree odd part
given exactly by its distinct simple children, all larger than the cutoff. The remaining
tasks separate branching entirely among retained vertices from the individual degrees
of the boundedly many exceptional parents. The two-child mixed contribution is already
bounded by Ω(c). The odd balance is from @Progren and the unique-parent lemma is from @DPS0340.
Counting the mixed class also settles the first proposed child of @ChristFollower873461's #46585. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2
open ArithmeticFunction Finset
open scoped Classical

private theorem column_bound {ι : Type*} (I : Finset ι) (S : Finset ℕ) (x : ι → ℕ) {c : ℕ}
    (hc : c ≠ 0) (hx : ∀ i ∈ I, x i ≠ 0) (prime : ∀ r ∈ S, Nat.Prime r)
    (balance : (∏ i ∈ I, x i) ∣ c * ∏ r ∈ S, r) (r : ℕ) :
    (∑ i ∈ I, (x i).factorization r) ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  have prodS : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r h => (prime r h).ne_zero
  have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hx) (mul_ne_zero hc prodS)).mpr balance r
  rwa [Nat.factorization_prod_apply hx, Nat.factorization_mul hc prodS, Finsupp.add_apply,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.factorization_prime_prod prime] at h

/-- Valuations left after counting the distinct simple divisors of each row
are exactly the core valuations of the product. -/
theorem surplus_eq {ι : Type*} (I : Finset ι) (S : Finset ℕ) (x : ι → ℕ) {c : ℕ}
    (hc : c ≠ 0) (hx : ∀ i ∈ I, x i ≠ 0)
    (prime : ∀ r ∈ S, Nat.Prime r) (outside : ∀ r ∈ S, ¬ r ∣ c)
    (balance : (∏ i ∈ I, x i) ∣ c * ∏ r ∈ S, r) :
    (∑ i ∈ I, (cardFactors (x i) - (S.filter (fun r => r ∣ x i)).card)) =
      ∑ r ∈ c.primeFactors, (∏ i ∈ I, x i).factorization r := by
  classical
  have localBudget (i : ι) (hi : i ∈ I) (r : ℕ) :
      (x i).factorization r ≤ c.factorization r + (if r ∈ S then 1 else 0) :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le ((x j).factorization r)) hi).trans (column_bound I S x hc hx prime balance r)
  have disj : Disjoint c.primeFactors S :=
    Finset.disjoint_left.mpr fun r hr hS => outside r hS (Nat.dvd_of_mem_primeFactors hr)
  have split (i : ι) (hi : i ∈ I) : cardFactors (x i) =
      (∑ r ∈ c.primeFactors, (x i).factorization r) + (S.filter (fun r => r ∣ x i)).card := by
    have supp : (x i).primeFactors ⊆ c.primeFactors ∪ S := by
      intro r hr
      by_contra absent
      have hnot := Finset.notMem_union.mp absent
      have bound := localBudget i hi r
      have z : c.factorization r = 0 := Finsupp.notMem_support_iff.mp hnot.1
      rw [z, if_neg hnot.2] at bound
      exact (Finsupp.mem_support_iff.mp hr) (Nat.eq_zero_of_le_zero bound)
    have simple : (∑ r ∈ S, (x i).factorization r) = (S.filter (fun r => r ∣ x i)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases div : r ∣ x i
      · rw [if_pos div]
        have bound := localBudget i hi r
        rw [Nat.factorization_eq_zero_of_not_dvd (outside r hr),if_pos hr] at bound
        have pos := (prime r hr).factorization_pos_of_dvd (hx i hi) div
        omega
      · rw [if_neg div, Nat.factorization_eq_zero_of_not_dvd div]
    rw [cardFactors_eq_sum_factorization]
    change (∑ r ∈ (x i).primeFactors, (x i).factorization r) = _
    calc
      _ = ∑ r ∈ c.primeFactors ∪ S, (x i).factorization r := Finset.sum_subset supp
        (fun r _ h => Finsupp.notMem_support_iff.mp h)
      _ = _ := by rw [Finset.sum_union disj, simple]
  calc
    _ = ∑ i ∈ I, ∑ r ∈ c.primeFactors, (x i).factorization r := Finset.sum_congr rfl
      (fun i hi => by rw [split i hi]; omega)
    _ = ∑ r ∈ c.primeFactors, ∑ i ∈ I, (x i).factorization r := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun r _ => (Nat.factorization_prod_apply hx).symm)

private theorem shift_product_dvd {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ p ∈ S, ordCompl[2] (1+p)) ∣ c * ∏ p ∈ S, p := by
  have prime (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨(hp p h).1, fun e => (hp p h).2 (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq ha hc prime hbal]
  exact dvd_mul_left _ _

/-- In a balanced unitary-perfect completion the sum of all these surpluses is
bounded by the number of prime factors of the fixed core, with multiplicity. -/
theorem shift_surplus {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∑ p ∈ S, (cardFactors (ordCompl[2] (1+p)) - (S.filter (fun r => r ∣ 1+p)).card)) ≤
      cardFactors c := by
  classical
  let x (p : ℕ) := ordCompl[2] (1+p)
  have hx (p : ℕ) (_ : p ∈ S) : x p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have hprime (p : ℕ) (h : p ∈ S) := (hp p h).1
  have outside (p : ℕ) (h : p ∈ S) : ¬ p ∣ c := fun d => (hp p h).2 (dvd_mul_of_dvd_right d _)
  have nz2 (p : ℕ) (h : p ∈ S) : p ≠ 2 := fun e =>
    (hp p h).2 (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have balance : (∏ p ∈ S, x p) ∣ c * ∏ p ∈ S, p := shift_product_dvd ha hc hp hbal
  have same (p : ℕ) : S.filter (fun r => r ∣ 1+p) = S.filter (fun r => r ∣ x p) := by
    apply Finset.filter_congr
    intro r hr
    exact ⟨fun d => Nat.dvd_ordCompl_of_dvd_not_dvd d
      (fun h => nz2 r hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime r hr)).mp h).symm),
      fun h => h.trans (Nat.ordCompl_dvd _ _)⟩
  have prodS : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r h => (hprime r h).ne_zero
  have upper (r : ℕ) (hr : r ∈ c.primeFactors) :
      (∏ p ∈ S, x p).factorization r ≤ c.factorization r := by
    have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hx)
      (mul_ne_zero hc.pos.ne' prodS)).mpr balance r
    have ns : r ∉ S := fun hs => outside r hs (Nat.dvd_of_mem_primeFactors hr)
    rwa [Nat.factorization_mul hc.pos.ne' prodS, Finsupp.add_apply,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.factorization_prime_prod hprime,if_neg ns, add_zero] at h
  calc
    _ = ∑ p ∈ S, (cardFactors (x p) - (S.filter (fun r => r ∣ x p)).card) :=
      Finset.sum_congr rfl (fun p _ => by rw [same p])
    _ = _ := surplus_eq S S x hc.pos.ne' hx hprime outside balance
    _ ≤ ∑ r ∈ c.primeFactors, c.factorization r := Finset.sum_le_sum upper
    _ = cardFactors c := cardFactors_eq_sum_factorization.symm

/-- For any finite set L of odd primes, at most Ω(c)+2|L| simple vertices
either lie in L or have a successor divisible by some prime of L. -/
theorem exceptional_count {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (L : Finset ℕ) (hL : ∀ r ∈ L, r.Prime ∧ r ≠ 2) :
    (S.filter (fun p => ¬ (p ∉ L ∧ ∀ r ∈ L, ¬ r ∣ 1+p))).card ≤
      cardFactors c + 2*L.card := by
  classical
  let x (p : ℕ) := ordCompl[2] (1+p)
  have hx (p : ℕ) (_ : p ∈ S) : x p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'
  have shiftProd := shift_product_dvd ha hc hp hbal
  have col (r : ℕ) (hr : r ∈ L) :
      (S.filter (fun p => r ∣ 1+p)).card ≤ c.factorization r + 1 := by
    rw [Finset.card_filter]
    calc
      _ ≤ ∑ p ∈ S, (x p).factorization r := by
        apply Finset.sum_le_sum
        intro p hs
        split_ifs with hd
        · apply (hL r hr).1.factorization_pos_of_dvd (hx p hs)
          exact Nat.dvd_ordCompl_of_dvd_not_dvd hd (fun h =>
            (hL r hr).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL r hr).1).mp h).symm)
        · exact Nat.zero_le _
      _ ≤ c.factorization r + (if r ∈ S then 1 else 0) :=
        column_bound S S x hc.pos.ne' hx (fun p h => (hp p h).1) shiftProd r
      _ ≤ _ := by split_ifs <;> omega
  have indicator (p : ℕ) :
      (if ¬ (p ∉ L ∧ ∀ r ∈ L, ¬ r ∣ 1+p) then 1 else 0 : ℕ) ≤
        (if p ∈ L then 1 else 0) + ∑ r ∈ L, (if r ∣ 1+p then 1 else 0 : ℕ) := by
    by_cases good : p ∉ L ∧ ∀ r ∈ L, ¬ r ∣ 1+p
    · rw [if_neg (not_not_intro good)]
      exact Nat.zero_le _
    · rw [if_pos good]
      by_cases mem : p ∈ L
      · rw [if_pos mem]; omega
      · rw [if_neg mem,zero_add]
        obtain ⟨r,hr,hd⟩ : ∃ r ∈ L, r ∣ 1+p := by
          by_contra! clean
          exact good ⟨mem,clean⟩
        have z := Finset.single_le_sum
          (f := fun r : ℕ => if r ∣ 1+p then 1 else 0) (fun _ _ => Nat.zero_le _) hr
        simpa only [if_pos hd] using z
  have core : (∑ r ∈ L, c.factorization r) ≤ cardFactors c := by
    rw [cardFactors_eq_sum_factorization]
    change _ ≤ ∑ r ∈ c.primeFactors, c.factorization r
    calc
      _ ≤ ∑ r ∈ L ∪ c.primeFactors, c.factorization r :=
        Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = _ := (Finset.sum_subset (Finset.subset_union_right (s₁ := L) (s₂ := c.primeFactors))
        (fun r _ h => Finsupp.notMem_support_iff.mp h)).symm
  rw [Finset.card_filter]
  calc
    _ ≤ ∑ p ∈ S, ((if p ∈ L then 1 else 0) + ∑ r ∈ L, (if r ∣ 1+p then 1 else 0 : ℕ)) :=
      Finset.sum_le_sum fun p _ => indicator p
    _ = (S.filter (fun p => p ∈ L)).card + ∑ r ∈ L, (S.filter (fun p => r ∣ 1+p)).card := by
      simp only [Finset.card_filter,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S) (t := L)]
    _ ≤ L.card + ∑ r ∈ L, (c.factorization r + 1) :=
      Nat.add_le_add (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2))
        (Finset.sum_le_sum col)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const, smul_eq_mul,mul_one]; omega

/-- An exceptional child appears in at most one shift, regardless of the
number of vertices or the size of the primes. -/
theorem marked_child_mass {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (E : Finset ℕ) (sub : E ⊆ S) :
    (∑ p ∈ S, (E.filter (fun r => r ∣ 1+p)).card) ≤ E.card := by
  classical
  calc
    _ = ∑ r ∈ E, (S.filter (fun p => r ∣ 1+p)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _r ∈ E, 1 := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.card_le_one.mpr
      intro p h q k
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp h
      obtain ⟨ks,kd⟩ := Finset.mem_filter.mp k
      exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.unique_shift_parent
        ha hc hp hbal (sub hr) hs ks hd kd
    _ = _ := by simp

/-- A shift avoiding the small odd primes has an exact squarefree odd part.
Its factors are precisely the simple children, and all exceed the cutoff. -/
theorem rough_shift_product {a c p B : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ v ∈ S, v.Prime ∧ ¬ v ∣ 2 ^ a * c)
    (hbal : (∏ v ∈ (2 ^ a * c).primeFactors, (1 + v ^ (2 ^ a * c).factorization v)) *
      (∏ v ∈ S, (1 + v)) = (2 * (2 ^ a * c)) * (∏ v ∈ S, v))
    (hB : c ≤ B) (hps : p ∈ S)
    (avoid : ∀ r ∈ (Finset.Icc 3 B).filter Nat.Prime, ¬ r ∣ 1+p) :
    ordCompl[2] (1+p) = ∏ r ∈ S.filter (fun r => r ∣ 1+p), r := by
  classical
  let x := ordCompl[2] (1+p)
  let C := S.filter (fun r => r ∣ 1+p)
  have hx : x ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have simple (r : ℕ) (hr : r ∈ S) := (hp r hr).1
  have cp (r : ℕ) (hr : r ∈ C) := simple r (Finset.mem_filter.mp hr).1
  have cs : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r h => (simple r h).ne_zero
  have hd : x ∣ c * ∏ r ∈ S, r :=
    (Finset.dvd_prod_of_mem (fun v => ordCompl[2] (1+v)) hps).trans (shift_product_dvd ha hc hp hbal)
  have val (r : ℕ) : x.factorization r ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
    have h := (Nat.factorization_le_iff_dvd hx (mul_ne_zero hc.pos.ne' cs)).mpr hd r
    rwa [Nat.factorization_mul hc.pos.ne' cs,Finsupp.add_apply,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.factorization_prime_prod simple] at h
  apply Nat.eq_of_factorization_eq hx (Finset.prod_ne_zero_iff.mpr fun r h => (cp r h).ne_zero)
  intro r
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.factorization_prime_prod cp]
  by_cases child : r ∈ C
  · rw [if_pos child]
    obtain ⟨rs,rd⟩ := Finset.mem_filter.mp child
    have nz : r ≠ 2 := fun e => (hp r rs).2 (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have rx : r ∣ x := Nat.dvd_ordCompl_of_dvd_not_dvd rd
      (fun h => nz ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (simple r rs)).mp h).symm)
    have lower := (simple r rs).factorization_pos_of_dvd hx rx
    have upper := val r
    have nc : ¬ r ∣ c := fun z => (hp r rs).2 (dvd_mul_of_dvd_right z _)
    rw [if_pos rs,Nat.factorization_eq_zero_of_not_dvd nc] at upper
    change x.factorization r=1
    omega
  · rw [if_neg child]
    by_contra z
    have mem : r ∈ x.primeFactors := Finsupp.mem_support_iff.mpr z
    have pr := Nat.prime_of_mem_primeFactors mem
    have rd : r ∣ 1+p := (Nat.dvd_of_mem_primeFactors mem).trans (Nat.ordCompl_dvd _ _)
    have ns : r ∉ S := fun h => child (Finset.mem_filter.mpr ⟨h,rd⟩)
    have upper := val r
    rw [if_neg ns,add_zero] at upper
    have rc : r ∣ c := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at upper
      exact z (Nat.eq_zero_of_le_zero upper)
    have le := Nat.le_of_dvd hc.pos rc
    have r2 : r ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (e ▸ rc))
    have two := pr.two_le
    exact avoid r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le.trans hB⟩,pr⟩) rd

/-- A row with at most two retained children spends either a unit of excess
prime multiplicity or at least one discarded child. -/
private theorem weighted_bound (S : Finset ℕ) (clean : ℕ → Prop) [DecidablePred clean]
    (m d g b : ℕ → ℕ) (D : ℕ) (split : ∀ p ∈ S, d p = g p + b p)
    (cap : ∀ p ∈ S, ¬ clean p → g p ≤ D) :
    (∑ p ∈ S.filter (fun p => 3 ≤ m p), (d p - 1)) ≤
      (∑ p ∈ S, (m p - d p)) + 2*(∑ p ∈ S,b p) +
      (∑ p ∈ S.filter (fun p => clean p ∧ 3 ≤ g p), g p) +
      (S.filter (fun p => ¬ clean p)).card * D := by
  classical
  have row (p : ℕ) (h : p ∈ S) :
      (if 3 ≤ m p then d p-1 else 0) ≤ m p-d p + 2*b p +
        (if clean p ∧ 3 ≤ g p then g p else 0) + (if ¬ clean p then D else 0) := by
    have parts := split p h
    by_cases large : 3 ≤ m p
    · rw [if_pos large]
      by_cases ok : clean p
      · rw [if_neg (not_not_intro ok)]
        by_cases many : 3 ≤ g p
        · rw [if_pos ⟨ok,many⟩]; omega
        · rw [if_neg (fun z => many z.2)]; omega
      · have bound := cap p h ok
        rw [if_pos ok,if_neg (fun z => ok z.1)]; omega
    · rw [if_neg large]
      exact Nat.zero_le _
  have exc : (∑ p ∈ S, if ¬ clean p then D else 0) =
      (S.filter (fun p => ¬ clean p)).card * D := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p ∈ S, (m p-d p + 2*b p + (if clean p ∧ 3 ≤ g p then g p else 0) +
        (if ¬ clean p then D else 0)) := Finset.sum_le_sum row
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, exc, Finset.sum_filter]

/-- Bound the total number of retained children at retained shifts that have at least three
such children. All odd factors of both levels of shifts exceed the cutoff. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let B := max 3 c
      let L := (Finset.Icc 3 B).filter Nat.Prime
      let clean := fun p : ℕ => p ∉ L ∧ ∀ r ∈ L, ¬r ∣ 1+p
      let g := fun p : ℕ => ((S.filter clean).filter (fun r => r ∣ 1+p)).card
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      (∀ p ∈ S, clean p → B < p ∧ ordCompl[2] (1+p) =
        (∏ r ∈ S.filter (fun r => r ∣ 1+p),r) ∧ ∀ r ∈ S, r ∣ 1+p → B < r) →
      (∑ p ∈ S.filter (fun p => clean p ∧ 3 ≤ g p), g p) ≤ N

/-- Bound a single exceptional parent's number of retained children. Only a bounded
number of parents can be exceptional for each fixed core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let B := max 3 c
      let L := (Finset.Icc 3 B).filter Nat.Prime
      let clean := fun p : ℕ => p ∉ L ∧ ∀ r ∈ L, ¬r ∣ 1+p
      let g := fun p : ℕ => ((S.filter clean).filter (fun r => r ∣ 1+p)).card
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      (∀ p ∈ S, clean p → B < p ∧ ordCompl[2] (1+p) =
        (∏ r ∈ S.filter (fun r => r ∣ 1+p),r) ∧ ∀ r ∈ S, r ∣ 1+p → B < r) →
      ∀ p ∈ S, ¬clean p → g p ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  intro normal exceptional c hc hpow
  obtain ⟨K,hK⟩ := normal c hc hpow
  obtain ⟨D,hD⟩ := exceptional c hc hpow
  let B := max 3 c
  let L := (Finset.Icc 3 B).filter Nat.Prime
  let clean (p : ℕ) : Prop := p ∉ L ∧ ∀ r ∈ L, ¬r ∣ 1+p
  let M := cardFactors c + 2*L.card
  refine ⟨cardFactors c + 2*M + K + M*D, ?_⟩
  intro a S
  dsimp only
  intro ha hs inside hp bal
  have apos : 0 < a := by omega
  let E := S.filter (fun p => ¬clean p)
  let C := S.filter clean
  let d (p : ℕ) := (S.filter (fun r => r ∣ 1+p)).card
  let g (p : ℕ) := (C.filter (fun r => r ∣ 1+p)).card
  let b (p : ℕ) := (E.filter (fun r => r ∣ 1+p)).card
  let m (p : ℕ) := cardFactors (ordCompl[2] (1+p))
  have shape (p : ℕ) (ps : p ∈ S) (ok : clean p) :
      B < p ∧ ordCompl[2] (1+p) = (∏ r ∈ S.filter (fun r => r ∣ 1+p), r) ∧
        ∀ r ∈ S, r ∣ 1+p → B < r := by
    have small (r : ℕ) (rs : r ∈ S) (rb : r ≤ B) : r ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (inside rs)).1,rb⟩,(hp r rs).1⟩
    refine ⟨lt_of_not_ge (fun h => ok.1 (small p ps h)),?_,?_⟩
    · exact rough_shift_product apos hc hp bal (le_max_right _ _) ps ok.2
    · intro r rs rd
      exact lt_of_not_ge (fun h => ok.2 r (small r rs h) rd)
  have normalBound : (∑ p ∈ S.filter (fun p => clean p ∧ 3 ≤ g p), g p) ≤ K :=
    hK a S ha hs inside hp bal shape
  have exceptionalBound : ∀ p ∈ S, ¬clean p → g p ≤ D := hD a S ha hs inside hp bal shape
  have exc : E.card ≤ M := exceptional_count apos hc hp bal L (by
    intro r hr
    obtain ⟨iv,pr⟩ := Finset.mem_filter.mp hr
    exact ⟨pr,by have h := (Finset.mem_Icc.mp iv).1; omega⟩)
  have badSum : (∑ p ∈ S, b p) ≤ E.card :=
    marked_child_mass apos hc hp bal E (Finset.filter_subset _ _)
  have parts (p : ℕ) (_ : p ∈ S) : d p = g p+b p := by
    change (S.filter (fun r => r ∣ 1+p)).card =
      ((S.filter clean).filter (fun r => r ∣ 1+p)).card +
      ((S.filter (fun r => ¬clean r)).filter (fun r => r ∣ 1+p)).card
    rw [Finset.filter_comm (p := clean) (q := fun r => r ∣ 1+p) S,
      Finset.filter_comm (p := fun r => ¬clean r) (q := fun r => r ∣ 1+p) S]
    exact (Finset.card_filter_add_card_filter_not clean).symm
  have mixed : (∑ p ∈ S, (m p-d p)) ≤ cardFactors c := shift_surplus apos hc hp bal
  apply (weighted_bound S clean m d g b D parts exceptionalBound).trans
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mixed
    (Nat.mul_le_mul_left 2 (badSum.trans exc))) normalBound) (Nat.mul_le_mul_right D exc)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2
