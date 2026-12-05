import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2

/-! Cancellation adapted from PR #96400 by @Satoshi-Kusumoto. Support recovery from notes 424045–424047. -/
namespace OMA.Erdos1052
open Finset

private theorem predecessor_bound {q r : ℕ} (hq : q.Prime ∧ 3 < q)
    (hr : r.Prime ∧ 3 < r) (hd : r ∣ q+1) : 2*(r-1) ≤ q-1 := by
  obtain ⟨k,hk⟩ := hq.1.odd_of_ne_two (by omega)
  have ev : 2 ∣ q+1 := ⟨k+1,by omega⟩
  have cop := (Nat.coprime_primes Nat.prime_two hr.1).mpr (by omega)
  have := Nat.le_of_dvd (by omega : 0 < q+1) (cop.mul_dvd_of_dvd_of_dvd ev hd)
  omega

private theorem ledger_closed {P : Finset ℕ}
    (ledger : ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0)
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (h3 : 3 < r) (hd : r ∣ q+1) : r ∈ P := by
  by_contra no
  have cap := ledger r h3
  rw [if_neg no] at cap
  have low := single_le_sum (f:=fun p : ℕ => (p+1).factorization r) (fun _ _ => Nat.zero_le _) hq
  have := hr.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
  omega

theorem support_subset_of_free_and_closed {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) {U : Set ℕ}
    (hfree : ∀ r ∈ P, (∀ p ∈ P, ¬ r ∣ p + 1) → r ∈ U)
    (hclosed : ∀ p ∈ P, p ∈ U → ∀ r ∈ P, r ∣ p + 1 → r ∈ U) :
    ∀ r ∈ P, r ∈ U := by
  classical
  intro r hr
  by_contra hru
  let missing := P.filter (fun p => p ∉ U)
  have nonempty : missing.Nonempty := ⟨r, mem_filter.mpr ⟨hr,hru⟩⟩
  let m := missing.max' nonempty
  have hm : m ∈ P ∧ m ∉ U := mem_filter.mp (missing.max'_mem nonempty)
  apply hm.2
  apply hfree m hm.1
  intro q hq hd
  by_cases hqu : q ∈ U
  · exact hm.2 (hclosed q hq hqu m hm.1 hd)
  · have hqm : q ≤ m := missing.le_max' q (mem_filter.mpr ⟨hq,hqu⟩)
    have size := predecessor_bound (hP q hq) (hP m hm.1) hd
    have := (hP m hm.1).2
    omega

end OMA.Erdos1052

namespace OMA.Erdos1052
open Finset
open scoped Classical

theorem recover_support (P : Finset ℕ) (b : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (ledger : ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤
      if r ∈ P then 1 else 0) :
    let F := P.filter (fun r => ∀ p ∈ P, ¬ r ∣ p+1)
    let M := 3^b * ∏ p ∈ F, p
    (range (M+1)).filter (fun y => ∃ q ∈ M.primeFactors, 3 < q ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x+1) q y) = P := by
  classical
  let F := P.filter (fun r => ∀ p ∈ P, ¬ r ∣ p+1)
  let M := 3^b * ∏ p ∈ F, p
  let R := fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x+1
  let C := (range (M+1)).filter (fun y => ∃ q ∈ M.primeFactors, 3 < q ∧ Relation.ReflTransGen R q y)
  change C = P
  have hFP : F ⊆ P := filter_subset _ _
  have pos : 0 < M := Nat.mul_pos (by positivity) (Finset.prod_pos (fun r hr => (hP _ (hFP hr)).1.pos))
  have source {q : ℕ} (hq : q ∈ M.primeFactors) (hq3 : 3 < q) : q ∈ P := by
    obtain ⟨qp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    rcases qp.dvd_mul.mp hd with h | h
    · have h' := qp.dvd_of_dvd_pow h
      have := Nat.le_of_dvd (by decide : 0 < 3) h'
      omega
    · obtain ⟨r,hr,hqr⟩ := (qp.prime.dvd_finsetProd_iff _).mp h
      have rr := (hP _ (hFP hr)).1
      exact ((Nat.prime_dvd_prime_iff_eq qp rr).mp hqr) ▸ hFP hr
  have closed {x y : ℕ} (hx : x ∈ P) (edge : R x y) : y ∈ P := by
    obtain ⟨yp,y3,yd⟩ := edge
    exact ledger_closed ledger hx yp y3 yd
  apply Subset.antisymm
  · intro y hy
    obtain ⟨bound,q,hq,q3,reach⟩ := mem_filter.mp hy
    clear hy bound
    induction reach with
    | refl => exact source hq q3
    | tail path edge ih => exact closed ih edge
  · apply support_subset_of_free_and_closed hP (U := (C : Set ℕ))
    · intro r hr free
      have rf : r ∈ F := mem_filter.mpr ⟨hr,free⟩
      have rM : r ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r : ℕ => r) rf) _
      have fac := (hP r hr).1.mem_primeFactors rM pos.ne'
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd pos rM; omega),
        r,fac,(hP r hr).2,Relation.ReflTransGen.refl⟩
    · intro x hx xc y hy hd
      obtain ⟨bound,q,hq,q3,path⟩ := mem_filter.mp xc
      obtain ⟨yp,y3⟩ := hP y hy
      have size := predecessor_bound (hP x hx) (hP y hy) hd
      have xmax := mem_range.mp bound
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),q,hq,q3,path.tail ⟨yp,y3,hd⟩⟩

end OMA.Erdos1052

namespace OMA.Erdos1052
open Finset

theorem iterated_recovery (P : Finset ℕ) (b : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (ledger : ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let F := P.filter (fun r => ∀ p ∈ P, ¬ r ∣ p+1)
    let M := 3^b * ∏ p ∈ F, p
    let seed := M.primeFactors.filter (3 < ·)
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun p => (p+1).primeFactors.filter (3 < ·))
    grow^[M.log2] seed = P := by
  classical
  let F := P.filter (fun r => ∀ p ∈ P, ¬ r ∣ p+1)
  let M := 3^b * ∏ p ∈ F, p
  let seed := M.primeFactors.filter (3 < ·)
  let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun p => (p+1).primeFactors.filter (3 < ·))
  let U := fun n : ℕ => grow^[n] seed
  change U M.log2 = P
  have pos : 0 < M := Nat.mul_pos (by positivity)
    (prod_pos fun q hq => (hP q (mem_filter.mp hq).1).1.pos)
  have canonical := recover_support P b hP ledger
  dsimp only at canonical
  have bound {q : ℕ} (hq : q ∈ P) : q ≤ M := by
    rw [← canonical] at hq
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
  have in_seed {q : ℕ} (hq : q ∈ P) (free : ∀ p ∈ P, ¬ q ∣ p+1) : q ∈ seed := by
    have qF : q ∈ F := mem_filter.mpr ⟨hq,free⟩
    have qM : q ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun a : ℕ => a) qF) _
    exact mem_filter.mpr ⟨(hP q hq).1.mem_primeFactors qM pos.ne', (hP q hq).2⟩
  have step (n : ℕ) : U (n+1) = grow (U n) := Function.iterate_succ_apply' ..
  have seeds (n : ℕ) : seed ⊆ U n := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => rw [step]; exact ih.trans (subset_union_left)
  have sub (n : ℕ) : U n ⊆ P := by
    induction n with
    | zero =>
      intro p hp
      obtain ⟨hfac,hgt⟩ := mem_filter.mp hp
      rw [← canonical]
      have hpM := Nat.le_of_dvd pos (Nat.mem_primeFactors.mp hfac).2.1
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpM),p,hfac,hgt,.refl⟩
    | succ n ih =>
      rw [step]
      refine union_subset ih ?_
      intro r hr
      obtain ⟨q,hq,hr⟩ := mem_biUnion.mp hr
      obtain ⟨hfac,hgt⟩ := mem_filter.mp hr
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hfac
      exact ledger_closed ledger (ih hq) prime hgt dvd
  have later {n r : ℕ} (hr : r ∈ P) (missing : r ∉ U n) : ∃ q ∈ P, r ∣ q+1 := by
    by_contra! none
    exact missing (seeds n (in_seed hr none))
  have far (n : ℕ) : ∀ r ∈ P, r ∉ U n → ∃ q ∈ P, 2^(n+1)*(r-1) ≤ q-1 := by
    induction n with
    | zero =>
      intro r hr missing
      obtain ⟨q,hq,hd⟩ := later hr missing
      exact ⟨q,hq,by simpa using predecessor_bound (hP q hq) (hP r hr) hd⟩
    | succ n ih =>
      intro r hr missing
      obtain ⟨p,hp,hd⟩ := later hr missing
      have pm : p ∉ U n := by
        intro pin
        apply missing
        rw [step]
        exact mem_union_right _ (mem_biUnion.mpr ⟨p,pin,mem_filter.mpr
          ⟨(hP r hr).1.mem_primeFactors hd (by omega), (hP r hr).2⟩⟩)
      obtain ⟨q,hq,farther⟩ := ih p hp pm
      refine ⟨q,hq,?_⟩
      calc
        2^(n+1+1)*(r-1) = 2^(n+1)*(2*(r-1)) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ 2^(n+1)*(p-1) := Nat.mul_le_mul_left _ (predecessor_bound (hP p hp) (hP r hr) hd)
        _ ≤ q-1 := farther
  apply Subset.antisymm (sub _)
  intro r hr
  by_contra miss
  obtain ⟨q,hq,faraway⟩ := far M.log2 r hr miss
  have hr3 := (hP r hr).2
  have large := Nat.le_mul_of_pos_right (2^(M.log2+1)) (by omega : 0 < r-1)
  have hi := ((Nat.log2_eq_iff pos.ne').mp (rfl : M.log2 = M.log2)).2
  have := bound hq
  omega

end OMA.Erdos1052

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2
open Finset

private lemma two_pow_pos : ∀ n : ℕ, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := two_pow_pos n
      omega

private lemma three_pow_pos : ∀ n : ℕ, 0 < 3 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := three_pow_pos n
      omega

private lemma two_pow_add : ∀ a b : ℕ, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 2 ^ ((a + b) + 1) = 2 ^ a * 2 ^ (b + 1)
      rw [pow_succ', pow_succ', two_pow_add a b]
      ring

private lemma three_pow_add : ∀ a b : ℕ, 3 ^ (a + b) = 3 ^ a * 3 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 3 ^ ((a + b) + 1) = 3 ^ a * 3 ^ (b + 1)
      rw [pow_succ', pow_succ', three_pow_add a b]
      ring

private lemma factorization_prod_pos {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (∀ x ∈ S, 0 < f x) →
    (∏ x ∈ S, f x).factorization r = ∑ x ∈ S, (f x).factorization r := by
  refine Finset.induction_on S ?_ ?_
  · intro _; simp
  · intro a s ha ih hf
    have ha0 : f a ≠ 0 := (hf a (by simp)).ne'
    have hs : ∀ x ∈ s, 0 < f x := fun x hx => hf x (by simp [hx])
    have hsp : (∏ x ∈ s, f x) ≠ 0 := (prod_pos hs).ne'
    rw [prod_insert ha, sum_insert ha, Nat.factorization_mul ha0 hsp, Finsupp.add_apply, ih hs]

private lemma sum_ite_eq_one (S : Finset ℕ) (q : ℕ) :
    (∑ x ∈ S, if x = q then 1 else 0) = if q ∈ S then 1 else 0 := by
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [sum_insert ha, ih]
    by_cases h1 : a = q
    · subst h1
      simp [ha]
    · have hmem : (q ∈ insert a s) ↔ q ∈ s := by simp [Ne.symm h1]
      simp [h1, hmem]

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => by
    have := (hS p hp).two_le
    omega
  rw [factorization_prod_pos (fun p => p) q hpos]
  have hcongr : (∑ p ∈ S, p.factorization q) = ∑ p ∈ S, if p = q then 1 else 0 := by
    refine sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  rw [hcongr, sum_ite_eq_one]

private lemma dvd_of_factorization_pos {n p : ℕ} (hpos : 0 < n.factorization p) : p ∣ n :=
  Nat.dvd_of_factorization_pos hpos.ne'

private lemma prod_succ_cancellation {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ P \ leaf, r := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  have husedP : ∀ r ∈ used, r.Prime ∧ 3 < r := fun r hr => hP r (sdiff_subset hr)
  have hXpos : 0 < ∏ p ∈ P, (p + 1) := prod_pos fun _ _ => by omega
  have hUpos : 0 < ∏ r ∈ used, r := prod_pos fun r hr => by
    have := (husedP r hr).2; omega
  have h2pos : 0 < 2 ^ A := by positivity
  have h3pos : 0 < 3 ^ B := by positivity
  have h23pos : 0 < 2 ^ A * 3 ^ B := Nat.mul_pos h2pos h3pos
  have hYpos : 0 < 2 ^ A * 3 ^ B * ∏ r ∈ used, r := Nat.mul_pos h23pos hUpos
  suffices hfac : ∀ q : ℕ, q.Prime → (∏ p ∈ P, (p + 1)).factorization q =
      (2 ^ A * 3 ^ B * ∏ r ∈ used, r).factorization q by
    exact Nat.dvd_antisymm
      ((Nat.factorization_prime_le_iff_dvd hXpos.ne' hYpos.ne').mp fun q hq => (hfac q hq).le)
      ((Nat.factorization_prime_le_iff_dvd hYpos.ne' hXpos.ne').mp fun q hq => (hfac q hq).ge)
  intro q hq
  rw [factorization_prod_pos (fun p => p + 1) q (fun _ _ => by omega),
    Nat.factorization_mul h23pos.ne' hUpos.ne',
    Nat.factorization_mul h2pos.ne' h3pos.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    factorization_prod_primes (fun r hr => (husedP r hr).1) q]
  have hq2_ge : 2 ≤ q := hq.two_le
  by_cases hq2 : q = 2
  · subst hq2
    have h2not : 2 ∉ used := fun h => by have := (husedP 2 h).2; omega
    have hs2 : (Finsupp.single 2 A) 2 = A := by simp
    have hs3 : (Finsupp.single 3 B) 2 = 0 := by simp
    rw [hs2, hs3, if_neg h2not]
    dsimp only [A]
    omega
  · by_cases hq3 : q = 3
    · subst hq3
      have h3not : 3 ∉ used := fun h => by have := (husedP 3 h).2; omega
      have hs2 : (Finsupp.single 2 A) 3 = 0 := by simp
      have hs3 : (Finsupp.single 3 B) 3 = B := by simp
      rw [hs2, hs3, if_neg h3not]
      dsimp only [B]
      omega
    · have hq_gt3 : 3 < q := by omega
      have hs2 : (Finsupp.single 2 A) q = 0 := by simp [hq2]
      have hs3 : (Finsupp.single 3 B) q = 0 := by simp [hq3]
      rw [hs2, hs3, zero_add, zero_add]
      have hb := hlab q hq_gt3
      by_cases hqu : q ∈ used
      · obtain ⟨hqP, hqnotL⟩ := mem_sdiff.mp hqu
        rw [if_pos hqu]
        rw [if_pos hqP] at hb
        have hnall : ¬ ∀ p ∈ P, ¬ q ∣ p + 1 := fun hall =>
          hqnotL (mem_filter.mpr ⟨hqP, hall⟩)
        push Not at hnall
        obtain ⟨p, hpP, hqd⟩ := hnall
        have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization q)
          (fun _ _ => Nat.zero_le _) hpP
        have hpos := hq.factorization_pos_of_dvd (by omega) hqd
        omega
      · rw [if_neg hqu]
        by_cases hqP : q ∈ P
        · have hqL : q ∈ leaf := by
            by_contra hnl
            exact hqu (mem_sdiff.mpr ⟨hqP, hnl⟩)
          have hall := (mem_filter.mp hqL).2
          have hzero : ∀ p ∈ P, (p + 1).factorization q = 0 := by
            intro p hpP
            by_contra hnz
            exact hall p hpP (dvd_of_factorization_pos (by omega))
          exact sum_eq_zero hzero
        · rw [if_neg hqP] at hb
          exact Nat.le_zero.mp hb

private lemma cancel_SK_and_gap {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hB4 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    (S < K → 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D) ∧
    (S < K → 2 ^ (A + 7) < 2 ^ 128 * D → (2 ^ 128 + 1) * S < 2 ^ 128 * K) := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  let C := 3 ^ B * ∏ r ∈ used, r
  let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
  let D := M - 2 ^ (A + 7)
  have hcan : (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ used, r :=
    prod_succ_cancellation hP hlab
  have hsplitP : (∏ r ∈ used, r) * (∏ q ∈ leaf, q) = ∏ p ∈ P, p :=
    prod_sdiff (filter_subset _ P)
  have h128 : 128 * 2 ^ A = 2 ^ (A + 7) := by
    rw [two_pow_add A 7, show (2 : ℕ) ^ 7 = 128 by decide]
    ring
  have h243 : 3 ^ (5 - B) * 3 ^ B = 243 := by
    have hB : B ≤ 4 := hB4
    interval_cases B <;> norm_num
  have hS_eq : 128 * (∏ p ∈ P, (p + 1)) = 2 ^ (A + 7) * C := by
    dsimp only [C]
    rw [hcan]
    calc 128 * (2 ^ A * 3 ^ B * ∏ r ∈ used, r)
        = (128 * 2 ^ A) * (3 ^ B * ∏ r ∈ used, r) := by ring
      _ = 2 ^ (A + 7) * (3 ^ B * ∏ r ∈ used, r) := by rw [h128]
  have hK_eq : 243 * (∏ p ∈ P, p) = M * C := by
    dsimp only [M, C]
    rw [← hsplitP, ← h243]
    ring
  have hC_pos : 0 < C := by
    refine Nat.mul_pos (three_pow_pos B) (prod_pos fun r hr => ?_)
    have := (hP r (sdiff_subset hr)).2
    omega
  refine ⟨?_, ?_⟩
  · intro hSK
    rw [hS_eq, hK_eq] at hSK
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    change 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D
    dsimp only [D]
    exact ⟨hlt, by omega, by omega⟩
  · intro hSK hgap
    rw [hS_eq, hK_eq] at hSK ⊢
    change 2 ^ (A + 7) < 2 ^ 128 * D at hgap
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    have hM_eq : M = 2 ^ (A + 7) + D := by
      dsimp only [D]
      omega
    have hsmall : (2 ^ 128 + 1) * 2 ^ (A + 7) < 2 ^ 128 * M := by
      rw [Nat.add_mul, one_mul, hM_eq, Nat.mul_add]
      exact Nat.add_lt_add_left hgap _
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hsmall hC_pos

open Finset

/-- The small binary exponents form the bounded part of the product-gap problem. -/
def H1 : Prop := ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (∑ p ∈ P, (p+1).factorization 3) ≤ 4 →
    (∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∈ P → 13 ∈ P → 17 ∉ P →
    (∑ p ∈ P, (p+1).factorization 2) ≤ 128 →
    let S := 128 * ∏ p ∈ P, (p+1)
    let K := 243 * ∏ p ∈ P, p
    S < K → (2^128+1)*S < 2^128*K

/-- In the large range, an integer near a power of two determines every prime
in its only possible support. Factor the odd numerator, then repeatedly factor
successors. Both valuation tests and the free-prime product below are finite
calculations from the one input M. -/
def H2 : Prop := ∀ M : ℕ,
    let t := M.log2
    136 ≤ t → 2^t < M → 2^128 * (M-2^t) ≤ 2^t →
    let seed := M.primeFactors.filter (3 < ·)
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun p => (p+1).primeFactors.filter (3 < ·))
    let C := grow^[t] seed
    23 ∉ C → 137 ∉ C → 547 ∉ C →
    5 ∈ C → 7 ∈ C → 11 ∈ C → 13 ∈ C → 17 ∉ C →
    (∑ p ∈ C, (p+1).factorization 3) ≤ 4 →
    (∀ r ∈ C, (∑ p ∈ C, (p+1).factorization r) ≤ 1) →
    (∑ p ∈ C, (p+1).factorization 2) + 7 = t →
    let free := C.filter (fun r => ∀ p ∈ C, ¬ r ∣ p+1)
    3^(5 - ∑ p ∈ C, (p+1).factorization 3) * (∏ q ∈ free, q) ≠ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H3 := by
  intro small large P h no23 no137 no547 has5 has7 has11 has13 no17
  obtain ⟨hp,budget,ledger⟩ := h
  dsimp only
  intro less
  let A := ∑ p ∈ P, (p+1).factorization 2
  let B := ∑ p ∈ P, (p+1).factorization 3
  let T := A + 7
  let free := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p+1)
  let M := 3^(5-B) * ∏ q ∈ free, q
  by_cases low : A ≤ 128
  · exact small P hp budget ledger no23 no137 no547 has5 has7 has11 has13 no17 low less
  have high : 136 ≤ T := by dsimp [T]; omega
  have can := cancel_SK_and_gap hp budget ledger
  dsimp only at can
  obtain ⟨gt,positive,eqn⟩ := can.1 less
  change 2^T < M at gt
  change 1 ≤ M-2^T at positive
  change M = 2^T + (M-2^T) at eqn
  apply can.2 less
  change 2^T < 2^128 * (M-2^T)
  by_contra! bad
  have nz : M ≠ 0 := by omega
  have exp : M.log2 = T := by
    apply (Nat.log2_eq_iff nz).mpr
    refine ⟨gt.le, ?_⟩
    rw [pow_succ]
    have twice : 2*(M-2^T) ≤ 2^T :=
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^128)).trans bad
    omega
  have recovered := OMA.Erdos1052.iterated_recovery P (5-B) hp ledger
  let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun p => (p+1).primeFactors.filter (3 < ·))
  change grow^[M.log2] (M.primeFactors.filter (3 < ·)) = P at recovered
  have invalid := large M
  dsimp only at invalid
  specialize invalid (exp ▸ high) (exp ▸ gt) (exp ▸ bad)
  rw [recovered] at invalid
  have caps (r : ℕ) (hr : r ∈ P) : (∑ p ∈ P, (p+1).factorization r) ≤ 1 := by
    simpa only [if_pos hr] using ledger r (hp r hr).2
  exact invalid no23 no137 no547 has5 has7 has11 has13 no17 budget caps exp.symm rfl

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R2
