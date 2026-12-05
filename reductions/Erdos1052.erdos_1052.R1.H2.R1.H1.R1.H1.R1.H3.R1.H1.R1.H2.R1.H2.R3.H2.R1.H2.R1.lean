import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1
import Mathlib.Tactic

/-!
For the fixed exponent 764, discard the primes spending a factor of three and
their immediate parents. Along any remaining single-child edge, the endpoints
are 1 modulo 3 and the multiplier is an odd power of two. Modulo 5 the only
cycles are the single classes 1 and 3. Thus a separate bounded rank on each
of the classes 1 and 13 modulo 15 suffices. The number of exceptional vertices
is controlled by the Mersenne leaves and the three-adic budget. Fixed-cardinality
finiteness uses the product theorem in the first reduction of this problem.
The support-square and forest-counting lemmas are from reduction
Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3. The residue transition and the
pruning of sources and parents spending a factor of three are specific to this argument.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1) * (1+3^764) * (∏ p ∈ P, (p+1)) =
      2^(m+1) * 3^764 * ∏ p ∈ P, p →
    (P.filter fun p => ∃ j : ℕ, p+1 = 2^j).card ≤ M

def H2 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1) * (1+3^764) * (∏ p ∈ P, (p+1)) =
      2^(m+1) * 3^764 * ∏ p ∈ P, p →
    ∃ rank : ℕ → ℕ, (∀ p ∈ P, rank p ≤ D) ∧
      ∀ p ∈ P, ∀ q ∈ P, p % 15 = 1 → q % 15 = 1 →
        (∃ j : ℕ, p+1 = 2^j*q) → rank q < rank p

def H3 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1) * (1+3^764) * (∏ p ∈ P, (p+1)) =
      2^(m+1) * 3^764 * ∏ p ∈ P, p →
    ∃ rank : ℕ → ℕ, (∀ p ∈ P, rank p ≤ D) ∧
      ∀ p ∈ P, ∀ q ∈ P, p % 15 = 13 → q % 15 = 13 →
        (∃ j : ℕ, p+1 = 2^j*q) → rank q < rank p

theorem residue_descent {p q j : ℕ} (hp : p%3=1) (hq : q%3=1)
    (pnonzero : p%5 ≠ 0) (qnonzero : q%5 ≠ 0) (edge : p+1=2^j*q) :
    let band := fun x : ℕ => if x%5=4 then 0 else x%5
    band q < band p ∨ (p%15=1 ∧ q%15=1) ∨ (p%15=13 ∧ q%15=13) := by
  have power : 2^j % 15 = 1 ∨ 2^j % 15 = 2 ∨ 2^j % 15 = 4 ∨ 2^j % 15 = 8 := by
    clear edge
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have relation := congrArg (· % 15) edge
  simp only [Nat.mul_mod (2^j) q 15] at relation
  have qcases : q%15=1 ∨ q%15=4 ∨ q%15=7 ∨ q%15=13 := by omega
  dsimp only
  rcases power with h|h|h|h <;> rcases qcases with l|l|l|l <;>
    rw [h,l] at relation <;> norm_num at relation <;>
    split_ifs <;> omega

theorem finite_m_of_card (K : ℕ) : ∃ M : ℕ, ∀ m : ℕ, 0 < m → m%2=0 →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) → P.card ≤ K →
    (2^m+1) * (1+3^764) * (∏ p ∈ P, (p+1)) =
      2^(m+1) * 3^764 * ∏ p ∈ P, p → m ≤ M := by
  classical
  let packs := ⋃ k ∈ (range (K+3) : Set ℕ),
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1+(q:ℝ)⁻¹) = 2}
  have finitePacks : packs.Finite := (range (K+3)).finite_toSet.biUnion
    (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv k 2)
  obtain ⟨M, cap⟩ := (finitePacks.biUnion (fun T _ => T.finite_toSet)).bddAbove
  refine ⟨M, ?_⟩
  intro m pos even P primes size balance
  have hm2 : 2 ≤ m := by omega
  let binary : ℕ := 2^m
  let ternary : ℕ := 3^764
  have bpos : 0 < binary := pow_pos (by decide) _
  have tpos : 0 < ternary := pow_pos (by decide) _
  have bn : binary ∉ P := fun h => Nat.Prime.not_prime_pow hm2 (primes _ h).1
  have tn : ternary ∉ P := fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 764) (primes _ h).1
  have different : binary ≠ ternary := by
    intro h
    have divb : 2 ∣ binary := dvd_pow_self 2 pos.ne'
    have divt : ¬ 2 ∣ ternary := by
      intro bad
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow bad)
    exact divt (h ▸ divb)
  let T := insert binary (insert ternary P)
  have binsert : binary ∉ insert ternary P := by simp [different,bn]
  have positive : ∀ q ∈ T, 0 < q := by
    intro q hq
    rcases mem_insert.mp hq with eq | hq
    · exact eq.symm ▸ bpos
    rcases mem_insert.mp hq with eq | hq
    · exact eq.symm ▸ tpos
    exact (primes q hq).1.pos
  have number : T.card = P.card+2 := by simp [T,binsert,tn]
  have integral : ∏ q ∈ T, (q+1) = 2 * ∏ q ∈ T, q := by
    simp only [T,prod_insert binsert,prod_insert tn]
    rw [pow_succ 2 m] at balance
    change (binary+1) * (1+ternary) * _ = binary*2*ternary*_ at balance
    rw [Nat.add_comm 1 ternary] at balance
    simpa only [mul_assoc, mul_left_comm, mul_comm] using balance
  have realEq : ∏ q ∈ T, ((q:ℝ)+1) = 2 * ∏ q ∈ T, (q:ℝ) := by
    have castEq := congrArg (Nat.cast : ℕ → ℝ) integral
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using castEq
  have nz : (∏ q ∈ T, (q:ℝ)) ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => by exact_mod_cast (positive q hq).ne')
  have product : ∏ q ∈ T, (1+(q:ℝ)⁻¹) = 2 := by
    calc
      _ = ∏ q ∈ T, (((q:ℝ)+1)/q) := by
        apply prod_congr rfl
        intro q hq
        have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (positive q hq).ne'
        field_simp
      _ = _ := by rw [prod_div_distrib, div_eq_iff nz]; exact realEq
  have member : T ∈ packs := Set.mem_iUnion.mpr ⟨T.card, Set.mem_iUnion.mpr
    ⟨mem_range.mpr (by omega), rfl,positive,product⟩⟩
  have bmem : binary ∈ ⋃ T ∈ packs, (T : Set ℕ) :=
    Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨member,mem_insert_self ..⟩⟩
  exact m.lt_two_pow_self.le.trans (cap bmem)

theorem support_square_not_dvd {b d q : ℕ} {T : Finset ℕ}
    (hp : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬ t ∣ d) (hq : q ∈ T) :
    ¬ q ^ 2 ∣ 2 ^ b * d * ∏ t ∈ T, t := by
  obtain ⟨hprime, htwo, hd⟩ := hp q hq
  have hq2 : ¬ q ∣ 2 := fun h => htwo ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hprime.ne_one)
  have hrem : ¬ q ∣ ∏ t ∈ T.erase q, t := by
    intro h
    obtain ⟨p, hmem, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff id).mp h
    have hpq := Finset.mem_erase.mp hmem
    exact hpq.1 ((Nat.prime_dvd_prime_iff_eq hprime (hp p hpq.2).1).mp hdiv).symm
  intro hsquare
  have hsplit : 2 ^ b * d * (∏ t ∈ T, t) = q * (2 ^ b * d * ∏ t ∈ T.erase q, t) := by
    rw [← Finset.mul_prod_erase T (fun t => t) hq]
    ring
  rw [hsplit, pow_two, mul_dvd_mul_iff_left hprime.ne_zero] at hsquare
  rcases hprime.dvd_mul.mp hsquare with hleft | hright
  · rcases hprime.dvd_mul.mp hleft with hpow | hodd
    · exact hq2 (hprime.dvd_of_dvd_pow hpow)
    · exact hd hodd
  · exact hrem hright
theorem card_le (T : Finset ℕ) (children : ℕ → Finset ℕ) (rank : ℕ → ℕ) (D : ℕ)
    (inside : ∀ p ∈ T, children p ⊆ T)
    (unique_parent : ∀ p ∈ T, ∀ r ∈ T, ∀ q ∈ children p, q ∈ children r → p = r)
    (bounded : ∀ p ∈ T, rank p ≤ D)
    (decreases : ∀ p ∈ T, ∀ q, children p = {q} → rank q < rank p) :
    T.card ≤ (D + 1) * (2 * (T.filter (fun p => (children p).card = 0)).card) := by
  classical
  have count (A : Finset ℕ) (hA : A ⊆ T) :
      (A.biUnion children).card = ∑ p ∈ A, (children p).card := by
    apply card_biUnion
    intro p hp r hr hne
    exact disjoint_left.mpr fun q hqp hqr =>
      hne (unique_parent p (hA hp) r (hA hr) q hqp hqr)
  have edges : (∑ p ∈ T, (children p).card) ≤ T.card := by
    rw [← count T Subset.rfl]
    exact card_le_card (biUnion_subset.mpr inside)
  let special := T.filter (fun p => (children p).card ≠ 1)
  have hs : special.card ≤ 2 * (T.filter (fun p => (children p).card = 0)).card := by
    have localBound (n : ℕ) :
        1 + (if n ≠ 1 then 1 else 0) ≤ n + 2 * (if n = 0 then 1 else 0) := by
      split_ifs <;> omega
    have h := sum_le_sum (s := T) (fun p _ => localBound (children p).card)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
      sum_boole] at h
    have typed : T.card + special.card ≤ (∑ p ∈ T, (children p).card) +
        2 * (T.filter (fun p => (children p).card = 0)).card := by
      simpa [special] using h
    exact Nat.le_of_add_le_add_left (typed.trans (Nat.add_le_add_right edges _))
  let below (j : ℕ) := T.filter (fun p => rank p < j)
  have level (j : ℕ) : (below j).card ≤ j * special.card := by
    induction j with
    | zero => simp [below]
    | succ j ih =>
      let A := (below (j+1)).filter (fun p => (children p).card = 1)
      have inT : below (j+1) ⊆ T := filter_subset _ _
      have hA : A ⊆ T := (filter_subset _ _).trans inT
      have into : A.biUnion children ⊆ below j := by
        intro q hq
        obtain ⟨p, hp, hqp⟩ := mem_biUnion.mp hq
        have hu := (mem_filter.mp hp).2
        obtain ⟨r, hr⟩ := card_eq_one.mp hu
        have hqr : q = r := mem_singleton.mp (hr ▸ hqp)
        subst r
        have hprev := decreases p (hA hp) q hr
        have hlow := (mem_filter.mp (mem_filter.mp hp).1).2
        exact mem_filter.mpr ⟨inside p (hA hp) hqp, by omega⟩
      have unitCount : (A.biUnion children).card = A.card := by
        rw [count A hA]
        calc
          _ = ∑ _p ∈ A, 1 := sum_congr rfl fun _ hp => (mem_filter.mp hp).2
          _ = A.card := by simp
      have small : A.card ≤ (below j).card := unitCount ▸ card_le_card into
      have rest : ((below (j+1)).filter (fun p => (children p).card ≠ 1)).card ≤
          special.card := by
        apply card_le_card
        intro p hp
        obtain ⟨hl, hne⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨inT hl, hne⟩
      have split := card_filter_add_card_filter_not (s := below (j+1))
        (fun p => (children p).card = 1)
      calc
        _ = A.card + ((below (j+1)).filter (fun p => (children p).card ≠ 1)).card := split.symm
        _ ≤ j * special.card + special.card := Nat.add_le_add (small.trans ih) rest
        _ = (j + 1) * special.card := (Nat.succ_mul j _).symm
  have all : below (D+1) = T := by
    apply filter_eq_self.mpr
    exact fun p hp => Nat.lt_succ_of_le (bounded p hp)
  have h := level (D+1)
  rw [all] at h
  exact h.trans (Nat.mul_le_mul_left _ hs)

theorem pruned_successors {m : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (noThree : 3 ∉ P)
    (balance : (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) =
      2^(m+1)*3^764*∏ p ∈ P, p) :
    ∃ children : ℕ → Finset ℕ, (∀ p ∈ P, children p ⊆ P) ∧
      (∀ p ∈ P, ∀ r ∈ P, ∀ q ∈ children p, q ∈ children r → p=r) ∧
      (P.filter (fun p => (children p).card=0)).card ≤
        (P.filter (fun p => ∃ j : ℕ, p+1=2^j)).card + 1528 ∧
      ∀ p ∈ P, ∀ q, children p = {q} →
        p%3=1 ∧ q%3=1 ∧ p%5≠0 ∧ q%5≠0 ∧ ∃ j : ℕ, p+1=2^j*q := by
  classical
  let raw (p : ℕ) := P.filter fun q => q ∣ p+1
  let charged := P.filter (fun p => 3 ∣ p+1)
  let parents := P.filter (fun p => ∃ q ∈ charged, q ∣ p+1)
  let cut := charged ∪ parents
  let children (p : ℕ) : Finset ℕ := if p ∈ cut then ∅ else raw p
  have shiftProd : (∏ p ∈ P, (p+1)) ∣ 2^(m+1)*3^764*∏ p ∈ P, p := by
    rw [←balance]
    exact dvd_mul_left _ _
  have supplied (p : ℕ) (hp : p ∈ P) : p+1 ∣ 2^(m+1)*3^764*∏ r ∈ P, r :=
    (dvd_prod_of_mem (fun r => r+1) hp).trans shiftProd
  have noPower (q : ℕ) (hq : q ∈ P) : ¬q ∣ 3^764 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_three).mp
      ((prime q hq).1.dvd_of_dvd_pow h)
    exact noThree (eq ▸ hq)
  have square (q : ℕ) (hq : q ∈ P) : ¬ q^2 ∣ 2^(m+1)*3^764*∏ p ∈ P, p :=
    support_square_not_dvd (fun x hx => ⟨(prime x hx).1,(prime x hx).2,noPower x hx⟩) hq
  have belongs {p r : ℕ} (hp : p ∈ P) (hr : r.Prime) (r2 : r ≠ 2) (r3 : r ≠ 3)
        (dvd : r ∣ p+1) : r ∈ P := by
    rcases hr.dvd_mul.mp (dvd.trans (supplied p hp)) with small | inProd
    · rcases hr.dvd_mul.mp small with two | three
      · exact (r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow two))).elim
      · exact (r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow three))).elim
    · obtain ⟨v,hv,divisor⟩ := (hr.prime.dvd_finsetProd_iff id).mp inProd
      exact ((Nat.prime_dvd_prime_iff_eq hr (prime v hv).1).mp divisor).symm ▸ hv
  have uniqueParent {p r q : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hq : q ∈ P)
      (first : q ∣ p+1) (second : q ∣ r+1) : p = r := by
    by_contra ne
    apply square q hq
    apply dvd_trans _ shiftProd
    rw [← mul_prod_erase P (fun v => v+1) hp,pow_two]
    exact Nat.mul_dvd_mul first (second.trans (dvd_prod_of_mem (fun v => v+1)
      (mem_erase.mpr ⟨Ne.symm ne,hr⟩)))
  have chargeBudget : charged.card ≤ 764 := by
    have times := prod_dvd_prod_of_dvd (s:=charged) (fun _ => 3) (fun p : ℕ => p+1)
      (fun p hp => (mem_filter.mp hp).2)
    have power : 3^charged.card ∣ 2^(m+1)*3^764*∏ p ∈ P, p :=
      (by simpa using times : 3^charged.card ∣ ∏ p ∈ charged, (p+1)).trans
        ((prod_dvd_prod_of_subset charged P _ (filter_subset _ _)).trans shiftProd)
    have nprod : ¬ 3 ∣ ∏ p ∈ P, p := by
      intro divides
      obtain ⟨p,hp,dp⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp divides
      exact noThree (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp dp).symm ▸ hp)
    have nbase : ¬ 3 ∣ 2^(m+1) := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h => (Nat.prime_three.dvd_mul.mp h).elim nbase nprod)).pow_left charged.card
    have onlyThree : 3^charged.card ∣ (3:ℕ)^764 :=
      cop.dvd_of_dvd_mul_left ((Nat.mul_right_comm (2^(m+1)) (3^764) (∏ p ∈ P, p)) ▸ power)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp onlyThree
  have parentBudget : parents.card ≤ charged.card := by
    have pick : ∀ p ∈ parents, ∃ q ∈ charged, q ∣ p+1 := fun p hp => (mem_filter.mp hp).2
    choose! pickChild member divides using pick
    exact card_le_card_of_injOn pickChild member (fun p hp r hr eq =>
      uniqueParent (mem_filter.mp hp).1 (mem_filter.mp hr).1 (mem_filter.mp (member p hp)).1
        (divides p hp) (eq.symm ▸ divides r hr))
  have cutBudget : cut.card ≤ 1528 := by
    have bound := (card_union_le charged parents).trans (Nat.add_le_add chargeBudget (parentBudget.trans chargeBudget))
    exact bound
  have rawOf {p q : ℕ} (hq : q ∈ children p) : q ∈ raw p := by
    by_cases h : p ∈ cut
    · simp [children,h] at hq
    · simpa [children,h] using hq
  refine ⟨children,fun _ _ _ h => (mem_filter.mp (rawOf h)).1,
    fun _ hp _ hr _ h1 h2 => uniqueParent hp hr (mem_filter.mp (rawOf h1)).1
      (mem_filter.mp (rawOf h1)).2 (mem_filter.mp (rawOf h2)).2,?_,?_⟩
  · let mersenne := P.filter (fun p => ∃ j : ℕ, p+1=2^j)
    have cover : P.filter (fun p => (children p).card=0) ⊆ mersenne ∪ cut := by
      intro p hp
      obtain ⟨hp,empty⟩ := mem_filter.mp hp
      by_cases removal : p ∈ cut
      · exact mem_union_right _ removal
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hp,_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
      intro r primeR divides
      by_contra r2
      by_cases r3 : r=3
      · exact removal (mem_union_left _ (mem_filter.mpr ⟨hp,r3 ▸ divides⟩))
      have inRaw : r ∈ raw p := mem_filter.mpr ⟨belongs hp primeR r2 r3 divides,divides⟩
      have zero : (raw p).card=0 := by simpa [children,removal] using empty
      exact (card_pos.mpr ⟨r,inRaw⟩).ne' zero
    exact (card_le_card cover).trans ((card_union_le mersenne cut).trans (Nat.add_le_add_left cutBudget _))
  · intro p hp q singleton
    have live : p ∉ cut := by rintro h; simp [children,h] at singleton
    have one : raw p = {q} := by simpa [children,live] using singleton
    have iq : q ∈ raw p := one ▸ mem_singleton_self _
    obtain ⟨hq,divides⟩ := mem_filter.mp iq
    have pClean : ¬ 3 ∣ p+1 := fun h => live (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    have qClean : ¬ 3 ∣ q+1 := fun h => live (mem_union_right _ (mem_filter.mpr
      ⟨hp,q,mem_filter.mpr ⟨hq,h⟩,divides⟩))
    have residues {x : ℕ} (hx : x ∈ P) (clean : ¬3 ∣ x+1) : x%3=1 ∧ x%5≠0 := by
      have no3 : ¬3 ∣ x := fun h => noThree
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime x hx).1).mp h).symm ▸ hx)
      have first : x%3=1 := by omega
      refine ⟨first, ?_⟩
      intro bad
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (prime x hx).1).mp
        (Nat.dvd_of_mod_eq_zero bad)
      omega
    obtain ⟨hp3,hp5⟩ := residues hp pClean
    obtain ⟨hq3,hq5⟩ := residues hq qClean
    refine ⟨hp3,hq3,hp5,hq5,?_⟩
    obtain ⟨cofactor,factors⟩ := divides
    have nz : cofactor ≠ 0 := by rintro rfl; simp at factors
    have power : cofactor = 2^cofactor.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd nz
      intro r primeR inRest
      have inShift : r ∣ p+1 := factors ▸ dvd_mul_of_dvd_right inRest q
      by_contra r2
      have r3 : r≠3 := fun eq => pClean (eq ▸ inShift)
      have hraw : r ∈ raw p := mem_filter.mpr ⟨belongs hp primeR r2 r3 inShift,inShift⟩
      have eq : r=q := mem_singleton.mp (one ▸ hraw)
      apply square q hq
      apply dvd_trans _ (supplied p hp)
      rw [factors,pow_two]
      exact Nat.mul_dvd_mul dvd_rfl (eq ▸ inRest)
    exact ⟨_,by rw [factors,power,mul_comm]⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1.H2 := by
  classical
  rintro ⟨M,leaves⟩ ⟨D₁,oneRanks⟩ ⟨D₃,threeRanks⟩
  let W := D₁+D₃+1
  let K := (4*W+1)*(2*(M+1528))
  obtain ⟨cap,finish⟩ := finite_m_of_card K
  refine ⟨cap,?_⟩
  intro m pos even P prime noThree has41 has7 balance
  apply finish m pos even P prime _ balance
  have mersenne := leaves m pos even P prime noThree has41 has7 balance
  obtain ⟨rank₁,bound₁,step₁⟩ := oneRanks m pos even P prime noThree has41 has7 balance
  obtain ⟨rank₃,bound₃,step₃⟩ := threeRanks m pos even P prime noThree has41 has7 balance
  obtain ⟨children,inside,uniqueParent,ends,regular⟩ := pruned_successors prime noThree balance
  let band (p : ℕ) := if p%5=4 then 0 else p%5
  let localRank (p : ℕ) := if p%15=1 then rank₁ p else if p%15=13 then rank₃ p else 0
  let rank (p : ℕ) := band p * W + localRank p
  have hc (p : ℕ) : band p ≤ 3 := by dsimp [band]; split <;> omega
  have hr (p : ℕ) (hp : p ∈ P) : localRank p < W := by
    have := bound₁ p hp
    have := bound₃ p hp
    dsimp [localRank,W]
    split_ifs <;> omega
  have total : ∀ p ∈ P, rank p ≤ 4*W := by
    intro p hp
    have h := Nat.mul_le_mul_right W (hc p)
    have h' := hr p hp
    dsimp [rank]
    omega
  have decrease : ∀ p ∈ P, ∀ q, children p = {q} → rank q < rank p := by
    intro p hp q single
    have hq := inside p hp (single ▸ mem_singleton_self q)
    obtain ⟨p3,q3,p5,q5,pure⟩ := regular p hp q single
    obtain ⟨j,edge⟩ := pure
    rcases residue_descent p3 q3 p5 q5 edge with strict | ⟨p1,q1⟩ | ⟨p13,q13⟩
    · change band q < band p at strict
      have h := Nat.mul_le_mul_right W (Nat.succ_le_of_lt strict)
      rw [Nat.succ_mul] at h
      have := hr q hq
      dsimp [rank]
      omega
    · have b : band p = band q := by dsimp [band]; split_ifs <;> omega
      have h := step₁ p hp q hq p1 q1 ⟨j,edge⟩
      simpa [rank,localRank,p1,q1,b] using (Nat.add_lt_add_left h (band q * W))
    · have b : band p = band q := by dsimp [band]; split_ifs <;> omega
      have h := step₃ p hp q hq p13 q13 ⟨j,edge⟩
      simpa [rank,localRank,p13,q13,b] using (Nat.add_lt_add_left h (band q * W))
  exact (card_le P children rank (4*W) inside uniqueParent total decrease).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ends.trans (Nat.add_le_add_right mersenne 1528))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1
