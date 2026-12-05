import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @meteorite6

/-!
For a unitary perfect number with one repeated odd prime power z^e, split
the simple primes by their external source. If the binary part contributes
x factors of z, the complementary part consumes at most log₂(2 z^x) factors
of two. Its simple primes together with z^e have fixed abundancy 2^v/z^x
and cardinality at most v+1. An effective fixed-abundancy estimate gives
e ≤ (2x+3)·4z^x by removing the least denominator and bounding the height
at each step. H1 asks only about successors of primes reachable from the
binary seed.

For each remaining fixed e, H2 asks that one of two explicit coprime factors
of the squarefree number 2^a+1 have bounded prime divisors. Either factor
alone bounds a. H2 is needed only if a descendant of the upper factor
supplies z: otherwise, writing a=4k+2, we prove the concrete bound 2^k ≤ z^e.
The smoothness bound may depend on e, and the choice of factor on n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- If all denominators exceed m, clearing denominators in the abundance
gives this uniform elementary tail bound. -/
theorem min_tail (T : Finset ℕ) (m : ℕ) (h : ∀ q ∈ T, m < q) :
    m*(∏ q ∈ T, (q+1)) ≤ (m+2^T.card)*(∏ q ∈ T, q) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    have pbig : m+1 ≤ p := h p (Finset.mem_insert_self ..)
    have left := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have kpos : 1 ≤ 2^T.card := Nat.two_pow_pos _
    have step : (m+2^T.card)*(p+1) ≤ (m+2^T.card*2)*p := by
      nlinarith only [Nat.mul_le_mul_left (2^T.card) pbig, Nat.mul_le_mul_left m kpos]
    rw [Finset.prod_insert out,Finset.prod_insert out,Finset.card_insert_of_notMem out,pow_succ]
    calc
      _ = (m*(∏ q ∈ T, (q+1)))*(p+1) := by ring
      _ ≤ ((m+2^T.card)*(∏ q ∈ T, q))*(p+1) := Nat.mul_le_mul_right _ left
      _ = ((m+2^T.card)*(p+1))*(∏ q ∈ T, q) := by ring
      _ ≤ ((m+2^T.card*2)*p)*(∏ q ∈ T, q) := Nat.mul_le_mul_right _ step
      _ = _ := by ring

theorem minimum_le {T : Finset ℕ} (ne : T.Nonempty) {B A : ℕ}
    (hb : 0 < B) (pos : ∀ p ∈ T, 0 < p)
    (eqn : B*(∏ p ∈ T, (p+1)) = A*(∏ p ∈ T, p)) :
    T.min' ne ≤ 2^T.card*B+1 := by
  let p := T.min' ne
  have pp : 0 < p := pos p (T.min'_mem _)
  have pred : p-1+1=p := by omega
  have tail := min_tail T (p-1) (fun q hq => by have := T.min'_le q hq; change p ≤ q at this; omega)
  have strict := Finset.prod_lt_prod_of_nonempty pos (fun q _ => Nat.lt_succ_self q) ne
  have bigger : B+1 ≤ A := Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left strict hb).trans_eq eqn)
  have bound : (p-1)*A ≤ (p-1+2^T.card)*B := by
    apply Nat.le_of_mul_le_mul_right _ (Finset.prod_pos pos)
    calc
      _ = (p-1)*(A*(∏ q ∈ T, q)) := by ring
      _ = B*((p-1)*(∏ q ∈ T, (q+1))) := by rw [← eqn]; ring
      _ ≤ B*((p-1+2^T.card)*(∏ q ∈ T, q)) := Nat.mul_le_mul_left _ tail
      _ = _ := by ring
  change p ≤ _
  nlinarith only [pred, bound, Nat.mul_le_mul_left (p-1) bigger]

/-- A quantitative version of the fixed-abundance finiteness argument,
using unreduced denominators. Clearing the smallest term at most squares
the current height R*B+2. -/
theorem all_le (T : Finset ℕ) (A B R : ℕ) (hb : 0 < B) (hr : 2^T.card ≤ R)
    (pos : ∀ p ∈ T, 0 < p) (eqn : B*(∏ p ∈ T, (p+1)) = A*(∏ p ∈ T, p)) :
    ∀ p ∈ T, p ≤ (R*B+2)^(2^T.card) := by
  classical
  induction T using Finset.strongInduction generalizing A B with
  | H T ih =>
    intro q hq
    let ne : T.Nonempty := ⟨q,hq⟩
    let p := T.min' ne
    have pm : p∈T := T.min'_mem _
    have small : p ≤ R*B+1 := (minimum_le ne hb pos eqn).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right B hr) 1)
    by_cases same : q=p
    · rw [same]
      have step : R*B+2 ≤ (R*B+2)^(2^T.card) := by
        simpa using Nat.pow_le_pow_right (show 0 < R*B+2 by omega) (Nat.two_pow_pos T.card)
      exact (Nat.le_succ_of_le small).trans step
    · let U := T.erase p
      have proper : U ⊂ T := Finset.erase_ssubset pm
      have nextCard : U.card+1=T.card := Finset.card_erase_add_one pm
      have expo : 2*(2^U.card) = 2^T.card := by rw [← nextCard,pow_succ]; ring
      have room : 2^U.card ≤ R := (Nat.pow_le_pow_right (by decide) (by omega : U.card ≤ T.card)).trans hr
      have nextB : 0 < B*(p+1) := Nat.mul_pos hb (Nat.succ_pos p)
      have next : (B*(p+1))*(∏ r ∈ U, (r+1))=(A*p)*(∏ r ∈ U, r) := by
        rw [← Finset.mul_prod_erase T (fun p : ℕ => p+1) pm,
          ← Finset.mul_prod_erase T (fun p : ℕ => p) pm] at eqn
        dsimp [U]
        linear_combination eqn
      have bound := ih U proper (A*p) (B*(p+1)) nextB room
        (fun r hr => pos r (Finset.mem_of_mem_erase hr)) next q (Finset.mem_erase.mpr ⟨same,hq⟩)
      have height : R*(B*(p+1))+2 ≤ (R*B+2)^2 := by
        nlinarith only [Nat.mul_le_mul_left (R*B) (Nat.add_le_add_right small 1),
          Nat.zero_le (R*B)]
      exact bound.trans <| calc
        _ ≤ ((R*B+2)^2)^(2^U.card) := Nat.pow_le_pow_left height _
        _ = _ := by rw [← pow_mul,expo]

/-- In the repeated-prime component the charge x gives the explicit
bound e ≤ (2x+3)·4z^x, regardless of the total number of simple primes. -/
theorem effective_exponent {e x z v : ℕ} {S : Finset ℕ} (hz : 2 ≤ z)
    (budget : 2^v ≤ 2*z^x) (card : S.card ≤ v) (distinct : z^e ∉ S)
    (pos : ∀ p ∈ S, 0 < p)
    (comp : z^x*(1+z^e)*(∏ p ∈ S, (p+1))=2^v*z^e*(∏ p ∈ S, p)) :
    e ≤ (2*x+3)*(4*z^x) := by
  let T := insert (z^e) S
  have hr : 2^T.card ≤ 4*z^x := by
    change 2^(insert (z^e) S).card ≤ _
    rw [Finset.card_insert_of_notMem distinct,pow_succ]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) card
    omega
  have eqn : z^x*(∏ p ∈ T, (p+1))=2^v*(∏ p ∈ T, p) := by
    dsimp [T]
    rw [Finset.prod_insert distinct,Finset.prod_insert distinct]
    linear_combination comp
  have zpos : 0 < z := by omega
  have qBound := all_le T (2^v) (z^x) (4*z^x) (pow_pos zpos _) hr
    (fun p hp => by rcases Finset.mem_insert.mp hp with rfl|hs; exact pow_pos zpos _; exact pos p hs)
    eqn (z^e) (Finset.mem_insert_self ..)
  have xbase : 4*z^x*z^x+2 ≤ z^(2*x+3) := by
    have zz : 2^3 ≤ z^3 := Nat.pow_le_pow_left hz _
    have prodpos := Nat.mul_pos (pow_pos zpos x) (pow_pos zpos x)
    rw [show 2*x+3=(x+x)+3 by omega,pow_add,pow_add]
    nlinarith only [Nat.mul_le_mul_left (z^x*z^x) zz, prodpos]
  have total : z^e ≤ z^((2*x+3)*(4*z^x)) := calc
    _ ≤ _ := qBound
    _ ≤ (z^(2*x+3))^(2^T.card) := Nat.pow_le_pow_left xbase _
    _ ≤ (z^(2*x+3))^(4*z^x) := Nat.pow_le_pow_right (pow_pos zpos _) hr
    _ = _ := (pow_mul ..).symm
  by_contra! fail
  exact (not_lt_of_ge total) (Nat.pow_lt_pow_right (by omega) fail)


/-- The complement contains at most one prime per factor of two in its
coefficient, as all its successors are even. -/
theorem complement_card {z t v e : ℕ} {S : Finset ℕ} (hz : Odd z)
    (hp : ∀ p ∈ S, Odd p)
    (h : (1 + z ^ e) * ∏ p ∈ S, (p + 1) =
      2 ^ v * z ^ t * ∏ p ∈ S, p) : S.card ≤ v := by
  have ds : 2 ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hpm
    exact even_iff_two_dvd.mp (hp p hpm).add_one
  have d : 2 ^ S.card ∣ (2 ^ v) * (z ^ t * ∏ p ∈ S, p) := by
    rw [← mul_assoc, ← h]
    exact ds.trans (dvd_mul_left ..)
  have oddProd : Odd (∏ p ∈ S, p) := by
    have c : Nat.Coprime 2 (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right (fun p hpm => Nat.coprime_two_left.mpr (hp p hpm))
    exact Nat.coprime_two_left.mp c
  have odd : Odd (z ^ t * ∏ p ∈ S, p) := (hz.pow).mul oddProd
  have cop := (Nat.coprime_two_left.mpr odd).pow_left S.card
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (cop.dvd_of_dvd_mul_right d)

/-- A squarefree smooth number divides the product of the bounded integers. -/
theorem smooth_le {m B : ℕ} (hs : Squarefree m)
    (hb : ∀ p, p.Prime → p ∣ m → p ≤ B) : m ≤ ∏ q ∈ Finset.Icc 1 B, q := by
  have sub : m.primeFactors ⊆ Finset.Icc 1 B := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
      hb p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  have d := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) sub
  rw [Nat.prod_primeFactors_of_squarefree hs] at d
  exact Nat.le_of_dvd (Finset.prod_pos (fun q (hq : q ∈ Finset.Icc 1 B) => (Finset.mem_Icc.mp hq).1)) d

/-- The two factors are coprime since they are odd and their difference
is a power of two. The smaller factor already grows at least linearly
with the exponent. -/
theorem seed_pair (k : ℕ) :
    let w := 2 ^ k
    let L := 2*w*(w-1) + 1
    let H := 2*w*(w+1) + 1
    L.Coprime H ∧ L * H = 2 ^ (4*k+2) + 1 ∧ 4*k+2 ≤ 4*L ∧ 4*k+2 ≤ 4*H := by
  let w := 2 ^ k
  let L := 2*w*(w-1) + 1
  let H := 2*w*(w+1) + 1
  have hw : 0 < w := Nat.two_pow_pos k
  have hm : w-1+1=w := by omega
  have hL : L + 2*w = 2*w*w+1 := by dsimp [L]; nlinarith [congrArg (fun t : ℕ => 2*w*t) hm]
  have hH : H = L + 4*w := by dsimp [H]; nlinarith only [hL]
  have hpow : 2 ^ (4*k+2) = 4*w^4 := by
    change 2 ^ (4*k+2) = 4*(2^k)^4
    rw [show 4*k+2 = k*4+2 by omega, pow_add, pow_mul]; ring
  have hprod : L * H = 2 ^ (4*k+2) + 1 := by
    rw [hpow, hH]
    nlinarith [congrArg (fun t : ℕ => t*t) hL]
  have cop : L.Coprime H := by
    rw [hH, Nat.coprime_self_add_right]
    have odd : Odd L := ⟨w*(w-1), by dsimp [L]; ring⟩
    have cp := (Nat.coprime_two_right.mpr odd).pow_right (k+2)
    have power : 4*w = 2^(k+2) := by dsimp [w]; rw [pow_add]; ring
    rwa [power]
  have bound : 4*k+2 ≤ 4*L := by
    have growth := Nat.lt_two_pow_self (n := k)
    change k < w at growth
    by_cases small : w = 1
    · have kz : k = 0 := by omega
      simp [kz, L, w]
    · have large : 1 ≤ w-1 := by omega
      have lin := Nat.mul_le_mul_left (2*w) large
      dsimp [L]
      omega
  exact ⟨cop,hprod,bound,show 4*k+2 ≤ 4*H by omega⟩

theorem seed_bound_of_smooth_factor (k B : ℕ) (hs : Squarefree (2^(4*k+2)+1))
    (small : (∀ p, p.Prime → p ∣ 2*2^k*(2^k-1)+1 → p ≤ B) ∨
      (∀ p, p.Prime → p ∣ 2*2^k*(2^k+1)+1 → p ≤ B)) :
    4*k+2 ≤ 4 * ∏ q ∈ Finset.Icc 1 B, q := by
  let L := 2*2^k*(2^k-1)+1
  let H := 2*2^k*(2^k+1)+1
  obtain ⟨_,fac,lo,hi⟩ := seed_pair k
  have dl : L ∣ 2^(4*k+2)+1 := fac ▸ dvd_mul_right L H
  have dh : H ∣ 2^(4*k+2)+1 := fac ▸ dvd_mul_left H L
  rcases small with h|h
  · exact lo.trans (Nat.mul_le_mul_left _ (smooth_le (hs.squarefree_of_dvd dl) h))
  · exact hi.trans (Nat.mul_le_mul_left _ (smooth_le (hs.squarefree_of_dvd dh) h))

theorem avoiding_core (z a : ℕ) (hz : z ∈ ({11,17,19} : Finset ℕ)) (ha : a%4=2) :
    ¬ z ∣ 2^a+1 := by
  have hz' : z=11 ∨ z=17 ∨ z=19 := by simpa using hz
  rcases hz' with rfl | rfl | rfl
  · obtain ⟨t, ht⟩ : ∃ t, a=2*t := ⟨a/2, by omega⟩
    rw [ht, mul_comm 2, pow_mul]
    generalize 2 ^ t = x
    have table : ∀ u < 11, (u^2+1)%11 ≠ 0 := by decide
    have equiv : (x%11)^2 + 1 ≡ x^2 + 1 [MOD 11] :=
      ((Nat.mod_modEq x 11).pow 2).add_right 1
    intro d
    exact table (x%11) (Nat.mod_lt _ (by decide)) (Eq.trans equiv (Nat.mod_eq_zero_of_dvd d))
  · obtain ⟨t, ht⟩ : ∃ t, a=4*t+2 := ⟨a/4, by omega⟩
    intro div
    have tform : ∃ k, t=2*k ∨ t=2*k+1 := ⟨t/2, by omega⟩
    obtain ⟨k, hk | hk⟩ := tform
    · have h : 2 ^ a = 256 ^ k * 4 := by
        rw [show a=8*k+2 by omega,pow_add,pow_mul]; rfl
      rw [h] at div
      have eq : 256 ^ k ≡ 1 [MOD 17] := by
        simpa using (show 256 ≡ 1 [MOD 17] from by decide).pow k
      have v := (eq.mul_right 4).add_right 1
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd div] at v
      contradiction
    · have h : 2 ^ a = 256 ^ k * 64 := by
        rw [show a=8*k+6 by omega,pow_add,pow_mul]; rfl
      rw [h] at div
      have eq : 256 ^ k ≡ 1 [MOD 17] := by
        simpa using (show 256 ≡ 1 [MOD 17] from by decide).pow k
      have v := (eq.mul_right 64).add_right 1
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd div] at v
      contradiction
  · obtain ⟨t, ht⟩ : ∃ t, a=2*t := ⟨a/2, by omega⟩
    rw [ht, mul_comm 2, pow_mul]
    generalize 2 ^ t = x
    have table : ∀ u < 19, (u^2+1)%19 ≠ 0 := by decide
    have equiv : (x%19)^2 + 1 ≡ x^2 + 1 [MOD 19] :=
      ((Nat.mod_modEq x 19).pow 2).add_right 1
    intro d
    exact table (x%19) (Nat.mod_lt _ (by decide)) (Eq.trans equiv (Nat.mod_eq_zero_of_dvd d))

/-- Split the two external sources by peeling the largest remaining simple
prime. Adapted from SevenComponents.partition_source, allowing the prime 3. -/
theorem split_sources (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (eq : F*G*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P, p)) :
    ∃ L S : Finset ℕ, Disjoint L S ∧ L ∪ S = P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏ p ∈ L, (p+1)) = C*(∏ p ∈ L, p) ∧
      G*(∏ p ∈ S, (p+1)) = D*(∏ p ∈ S, p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p ∈ P := P.max'_mem _
      have prime := (pr p pm).1
      have ndiv (q) (hq : q ∈ P) : ¬ p ∣ q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have last := P.le_max' q hq
        by_cases same : p=q
        · subst q
          exact prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp d)
        · obtain ⟨_,py⟩ := prime.odd_of_ne_two (pr p pm).2
          obtain ⟨_,qy⟩ := (pr q hq).1.odd_of_ne_two (pr q hq).2
          omega
      have rhs : p ∣ M*(∏ q ∈ P, q) :=
        (Finset.dvd_prod_of_mem (fun q : ℕ => q) pm).trans (dvd_mul_left _ _)
      rw [← eq] at rhs
      have fg : p ∣ F ∨ p ∣ G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := Finset.erase_ssubset pm
      have sub (q) (hq : q ∈ T) := pr q (Finset.mem_of_mem_erase hq)
      rw [← Finset.mul_prod_erase P (fun q : ℕ => q+1) pm,
        ← Finset.mul_prod_erase P (fun q : ℕ => q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏ q ∈ T, (q+1)) = M*(∏ q ∈ T, q) := by
          apply Nat.eq_of_mul_eq_mul_left prime.pos
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,S,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪S := by rw [un]; exact Finset.notMem_erase _ _
        have l : p∉L := fun h => outside (Finset.mem_union_left _ h)
        have s : p∉S := fun h => outside (Finset.mem_union_right _ h)
        refine ⟨insert p L,S,Finset.disjoint_insert_left.mpr ⟨s,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [Finset.insert_union,un,Finset.insert_erase pm]
        · rw [Finset.prod_insert l,Finset.prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏ q ∈ T, (q+1)) = M*(∏ q ∈ T, q) := by
          apply Nat.eq_of_mul_eq_mul_left prime.pos
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,S,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪S := by rw [un]; exact Finset.notMem_erase _ _
        have l : p∉L := fun h => outside (Finset.mem_union_left _ h)
        have s : p∉S := fun h => outside (Finset.mem_union_right _ h)
        refine ⟨L,insert p S,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [Finset.union_insert,un,Finset.insert_erase pm]
        · rw [Finset.prod_insert s,Finset.prod_insert s,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

theorem source_le_coeff {F C : ℕ} {T : Finset ℕ} (pos : ∀ p ∈ T, 0 < p)
    (bal : F*(∏ p ∈ T, (p+1))=C*(∏ p ∈ T, p)) : F ≤ C :=
  Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F
    (Finset.prod_le_prod' (s:=T) fun p _ => Nat.le_succ p)).trans_eq bal) (Finset.prod_pos pos)

/-- Fixing the part of the repeated-prime multiplicity supplied by the
binary seed bounds the entire repeated prime power. -/
theorem bounded_power_of_left_charge
    {z a e C D : ℕ} {P L S : Finset ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (zP : z ∉ P) (un : L ∪ S = P)
    (cd : C*D=2^(a+1)*z^e)
    (left : (2^a+1)*(∏ p ∈ L, (p+1))=C*(∏ p ∈ L, p))
    (right : (1+z^e)*(∏ p ∈ S, (p+1))=D*(∏ p ∈ S, p)) :
    e ≤ (2*padicValNat z C+3)*(4*z^(padicValNat z C)) := by
  classical
  have : Fact z.Prime := ⟨hz⟩
  have hzpos := hz.pos
  have cdiv : C ∣ 2^(a+1)*z^e := cd ▸ dvd_mul_right C D
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cdiv
  obtain ⟨j,hj,fj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨x,hx,gx⟩ := (Nat.dvd_prime_pow hz).mp dg
  rw [fj,gx] at fg
  have vc : padicValNat z C = x := by
    rw [fg, padicValNat.mul (by positivity) (pow_ne_zero _ hz.ne_zero),
      padicValNat.pow, padicValNat.pow, padicValNat_self,
      padicValNat_primes (p := z) (q := 2) hz2]
    simp
  let v := a+1-j
  have jv : j+v=a+1 := by dsimp [v]; omega
  have hzsplit : z^x * z^(e-x) = z^e := by rw [← pow_add]; congr 1; omega
  have dform : D = 2^v * z^(e-x) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=C) (by rw [fg]; positivity)
    rw [cd,fg,←jv,pow_add]
    calc 2^j*2^v*z^e = (2^j*2^v)*(z^x*z^(e-x)) := by rw [hzsplit]
      _ = _ := by ring
  have simpleL (p) (hp : p ∈ L) := prime p (un ▸ Finset.mem_union_left S hp)
  have simpleS (p) (hp : p ∈ S) := prime p (un ▸ Finset.mem_union_right L hp)
  have hleft := source_le_coeff (fun p hp => (simpleL p hp).1.pos) left
  have vs : 2^v ≤ 2*z^x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    calc 2^j*2^v = 2^(a+1) := by rw [←pow_add,jv]
      _ ≤ 2*C := by rw [pow_succ]; omega
      _ = 2^j*(2*z^x) := by rw [fg]; ring
  rw [dform] at right
  have sCard := complement_card (hz.odd_of_ne_two hz2)
    (fun p hp => (simpleS p hp).1.odd_of_ne_two (simpleS p hp).2) right
  have outside : z^e ∉ S := by
    intro hm
    have p := (simpleS (z^e) hm).1
    have eq : z = z^e := (Nat.prime_dvd_prime_iff_eq hz p).mp
      (dvd_pow_self z (by rintro rfl; simp at p))
    exact zP (un ▸ Finset.mem_union_right L (eq ▸ hm))
  have comp : z^x*(1+z^e)*(∏ p ∈ S, (p+1))=2^v*z^e*(∏ p ∈ S, p) := by
    calc z^x*(1+z^e)*(∏ p ∈ S, (p+1)) =
        z^x*((1+z^e)*(∏ p ∈ S, (p+1))) := by ring
      _ = z^x*(2^v*z^(e-x)*(∏ p ∈ S, p)) := by rw [right]
      _ = 2^v*(z^x*z^(e-x))*(∏ p ∈ S, p) := by ring
      _ = _ := by rw [hzsplit]
  rw [vc]
  exact effective_exponent hz.two_le vs sCard outside (fun p hp => (simpleS p hp).1.pos) comp

/-- Every prime in the binary part is reached from a factor of its own
external source. A non-root prime has a strictly larger supplier in the
same part. -/
theorem reached_from_source {F C z : ℕ} {L : Finset ℕ}
    (simple : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (bal : F * (∏ p ∈ L, (p+1)) = C * (∏ p ∈ L, p)) :
    ∀ p ∈ L, ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ F ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p := by
  classical
  let R := fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1
  suffices all : ∀ k p, L.sup id - p = k → p ∈ L →
      ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ F ∧ Relation.ReflTransGen R r p by
    exact fun p hp => all _ p rfl hp
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hk hp
    obtain ⟨pp,p2,pz⟩ := simple p hp
    have d : p ∣ F * (∏ q ∈ L, (q+1)) := by
      rw [bal]
      exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp).trans (dvd_mul_left ..)
    rcases pp.dvd_mul.mp d with root | supplied
    · exact ⟨p,pp,p2,pz,root,.refl⟩
    · obtain ⟨q,hq,edge⟩ := (pp.prime.dvd_finsetProd_iff _).mp supplied
      have le := Nat.le_of_dvd (Nat.succ_pos q) edge
      have different : p ≠ q := by
        rintro rfl
        exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp edge)
      have ⟨_,op⟩ := pp.odd_of_ne_two p2
      have ⟨_,oq⟩ := (simple q hq).1.odd_of_ne_two (simple q hq).2.1
      have bound : q ≤ L.sup id := Finset.le_sup (f:=id) hq
      obtain ⟨r,pr,r2,rz,rd,path⟩ := ih (L.sup id-q) (by omega) q rfl hq
      exact ⟨r,pr,r2,rz,rd,path.tail ⟨pp,p2,pz,edge⟩⟩

theorem charge_le_sum {F C z : ℕ} {L : Finset ℕ}
    (hz : z.Prime) (seed : ¬ z ∣ F) (cpos : C ≠ 0)
    (simple : ∀ p ∈ L, 0 < p)
    (bal : F * (∏ p ∈ L, (p+1)) = C * (∏ p ∈ L, p)) :
    padicValNat z C ≤ ∑ p ∈ L, padicValNat z (p+1) := by
  classical
  have : Fact z.Prime := ⟨hz⟩
  have prod_val (T : Finset ℕ) :
      padicValNat z (∏ p ∈ T, (p+1)) = ∑ p ∈ T, padicValNat z (p+1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T out ih =>
      rw [Finset.prod_insert out, Finset.sum_insert out, padicValNat.mul (by omega)
        (Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q), ih]
  have fpos : F ≠ 0 := fun h => seed (h ▸ dvd_zero z)
  have v := congrArg (padicValNat z) bal
  rw [padicValNat.mul fpos (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p),
    padicValNat.mul cpos (Finset.prod_pos simple).ne', padicValNat.eq_zero_of_not_dvd seed,
    zero_add, prod_val] at v
  omega

/-- For a fixed repeated power, large binary exponents require a return to
`z` from the *upper* Aurifeuillean factor. Without one, the next possible
binary coefficient is at least twice the central power of two. -/
theorem upper_factor_returns {k z e : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (zP : z ∉ P)
    (avoid : ¬ z ∣ 2^(4*k+2)+1) (big : z^e < 2^k)
    (bal : (2^(4*k+2)+1)*(1+z^e)*(∏ p ∈ P, (p+1)) =
      2^(4*k+2+1)*z^e*(∏ p ∈ P, p)) :
    ∃ p r : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ z ∣ p+1 ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧
      r ∣ 2*2^k*(2^k+1)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p := by
  classical
  let w := 2^k
  let lo := 2*w*(w-1)+1
  let hi := 2*w*(w+1)+1
  let U := 2^(2*k+1)
  have hw : 0 < w := Nat.two_pow_pos k
  have central : U = 2*w*w := by
    dsimp [U,w]
    rw [show 2*k+1=k+k+1 by omega,pow_succ,pow_add]
    ring
  have squared : 2^(4*k+2+1) = 2*U*U := by
    dsimp [U]
    rw [show 4*k+2+1 = (2*k+1)+(2*k+1)+1 by omega,pow_succ,pow_add]
    ring
  have fac : lo*hi = 2^(4*k+2)+1 := (seed_pair k).2.1
  have balanced : hi*(lo*(1+z^e))*(∏ p ∈ P, (p+1)) =
      2^(4*k+2+1)*z^e*(∏ p ∈ P, p) := calc
    _ = (lo*hi)*(1+z^e)*(∏ p ∈ P, (p+1)) := by ring
    _ = _ := by rw [fac]; exact bal
  obtain ⟨L,S,_,un,C,D,cd,left,right⟩ := split_sources P _ _ _ pr balanced
  have simple (p) (hp : p ∈ L) : p.Prime ∧ p ≠ 2 ∧ p ≠ z := by
    have pm : p ∈ P := un ▸ Finset.mem_union_left S hp
    exact ⟨(pr p pm).1,(pr p pm).2, fun h => zP (h ▸ pm)⟩
  by_contra missing
  have nC : ¬ z ∣ C := by
    intro d
    have dl := d.trans (dvd_mul_right C (∏ p ∈ L, p))
    rw [← left] at dl
    rcases hz.dvd_mul.mp dl with root | grow
    · exact avoid (fac ▸ root.trans (dvd_mul_left hi lo))
    · obtain ⟨p,hp,edge⟩ := (hz.prime.dvd_finsetProd_iff _).mp grow
      obtain ⟨r,rp,r2,rz,rh,path⟩ := reached_from_source simple left p hp
      exact missing ⟨p,r,(simple p hp).1,(simple p hp).2.1,(simple p hp).2.2,edge,rp,r2,rz,rh,path⟩
  have cop := (hz.coprime_iff_not_dvd.mpr nC).symm.pow_right e
  have dC : C ∣ 2^(4*k+2+1)*z^e := cd ▸ dvd_mul_right C D
  obtain ⟨j,_,cj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cop.dvd_of_dvd_mul_right dC)
  have more : U < hi := by rw [central]; dsimp [hi]; nlinarith
  have uC := more.trans_le (source_le_coeff (fun p hp => (simple p hp).1.pos) left)
  have jhigh : 2*k+1 < j := by
    by_contra! h
    exact (not_le_of_gt uC) (cj ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have c2 : 2*U ≤ C := calc
    _ = 2^(2*k+1+1) := by dsimp [U]; rw [pow_succ]; ring
    _ ≤ _ := cj ▸ Nat.pow_le_pow_right (by decide : 0 < 2) jhigh
  have below := source_le_coeff (fun p hp => (pr p (un ▸ Finset.mem_union_right L hp)).1.pos) right
  have prod : (2*U)*(lo*(1+z^e)) ≤ (2*U)*(U*z^e) := calc
    _ ≤ C*D := Nat.mul_le_mul c2 below
    _ = _ := by rw [cd,squared]; ring
  have bound := Nat.le_of_mul_le_mul_left prod (show 0 < 2*U by dsimp [U]; positivity)
  have lw : lo + (2*w-1) = U := by
    have wm : w-1+1 = w := by omega
    have tw : 2*w-1+1 = 2*w := by omega
    dsimp [lo]
    rw [central]
    nlinarith only [congrArg (fun t : ℕ => 2*w*t) wm, tw]
  rw [← lw] at bound
  have gain : lo ≤ (2*w-1)*z^e := by nlinarith only [bound]
  have ez : z^e ≤ w-1 := by change z^e < w at big; omega
  have impossible : lo ≤ (2*w)*(w-1) := gain.trans (Nat.mul_le_mul (Nat.sub_le ..) ez)
  exact (Nat.not_succ_le_self _) impossible

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

/-- Uniformly bound the total valuation at `z` of successors in the forest
rooted at the binary seed. No descendants of the repeated-prime seed occur
in this sum. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11,17,19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d*w →
      Nat.Coprime w (1+z^d) ∧ ∀ b : ℕ, b ∣ 2^(n.factorization 2)+1 → ∀ T : Finset ℕ,
      (∀ p ∈ T, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ b*(1+z^d) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q*q ∣ b*(1+z^d)*∏ p ∈ T, (p+1)) →
    ∀ F : Finset ℕ, (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧
      r ∣ 2^(padicValNat 2 n)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
    (∑ p ∈ F, padicValNat z (p+1)) ≤ X

/-- At each fixed repeated exponent, consider the case where a descendant
of the upper binary factor supplies `z`. One of the two explicitly
displayed factors has bounded prime divisors; which one may depend on `n`. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11,17,19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d*w →
      Nat.Coprime w (1+z^d) ∧ ∀ b : ℕ, b ∣ 2^(n.factorization 2)+1 → ∀ T : Finset ℕ,
      (∀ p ∈ T, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ b*(1+z^d) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q*q ∣ b*(1+z^d)*∏ p ∈ T, (p+1)) →
    n.factorization z = e → ∀ k : ℕ, padicValNat 2 n = 4*k+2 →
    (∃ p r : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ z ∣ p+1 ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧
      r ∣ 2*2^k*(2^k+1)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x+1) r p) →
    (∀ p, p.Prime → p ∣ 2*2^k*(2^k-1)+1 → p ≤ B) ∨
    (∀ p, p.Prime → p ∣ 2*2^k*(2^k+1)+1 → p ≤ B)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨X,hX⟩ fixed
  let E := (2*X+3)*(4*19^X)
  let A (e : ℕ) := 4 * ∏ q ∈ Finset.Icc 1 (fixed e).choose, q
  refine ⟨max (4*19^E+2) ((Finset.range (E+1)).sup A), ?_⟩
  intro n hn z hzset unique he8 ha4 h20 h28 h3 h5 h7 h13 good
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨hz,hz2,_⟩ := (unique z).mpr rfl
  obtain ⟨zn,simplicity⟩ := OMA.ZW8S.simple_of_unique_repeated hn.2.ne' unique
  have zmem := Nat.mem_primeFactors.mpr ⟨hz,zn,hn.2.ne'⟩
  obtain ⟨pr,bal⟩ := kernel_balance_one hn zmem hz2 simplicity
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at pr
  change (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*(∏ p ∈ P, p) at bal
  have zP : z ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self z)
  have avoid := avoiding_core z a hzset ha4
  obtain ⟨L,S,_,un,C,D,cd,left,right⟩ :=
    split_sources P (2^a+1) (1+z^e) (2^(a+1)*z^e) pr bal
  have simple (p) (hp : p ∈ L) : p.Prime ∧ p ≠ 2 ∧ p ≠ z := by
    have m : p ∈ P := un ▸ Finset.mem_union_left S hp
    exact ⟨(pr p m).1,(pr p m).2,fun h => zP (h ▸ m)⟩
  have cpos : C ≠ 0 := by
    intro zero
    have pos := Nat.mul_pos (Nat.two_pow_pos (a+1)) (pow_pos hz.pos e)
    rw [zero,zero_mul] at cd
    omega
  have xle := (charge_le_sum hz avoid cpos (fun p hp => (simple p hp).1.pos) left).trans
    (hX n hn z hzset unique he8 ha4 h20 h28 h3 h5 h7 h13 good L (reached_from_source simple left))
  have z19 : z ≤ 19 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzset
    omega
  have exponent := bounded_power_of_left_charge hz hz2 pr zP un cd left right
  have e_le : e ≤ E := exponent.trans (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_left z19 _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 19) xle))))
  have pow_le : z^e ≤ 19^E := (Nat.pow_le_pow_left z19 e).trans (Nat.pow_le_pow_right (by decide) e_le)
  obtain ⟨_,_,_,_,no_square,_,_,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) hz) bal
  have sq : Squarefree (2^a+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp
    by_cases two : p=2
    · subst p
      intro d
      have dd := (dvd_mul_right 2 2).trans d
      have adiv : 2 ∣ 2^a := dvd_pow_self 2 (show a ≠ 0 by change a%4=2 at ha4; omega)
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right adiv).mp dd)
    by_cases core : p=z
    · subst p
      exact fun d => avoid ((dvd_mul_right z z).trans d)
    exact no_square p pp two (by simpa using core)
  let k := a/4
  have form : a = 4*k+2 := by
    change a%4=2 at ha4
    dsimp [k]
    omega
  by_cases big : z^e < 2^k
  · have witness := upper_factor_returns hz pr zP (form ▸ avoid) big (form ▸ bal)
    have smooth := (fixed e).choose_spec n hn z hzset unique he8 ha4 h20 h28 h3 h5 h7 h13 good rfl k form witness
    have a_le : a ≤ A e := form ▸ seed_bound_of_smooth_factor k _ (form ▸ sq) smooth
    exact (a_le.trans (Finset.le_sup (f:=A) (Finset.mem_range.mpr (by omega : e < E+1)))).trans (le_max_right ..)
  · have growth := Nat.lt_two_pow_self (n:=k)
    exact (show a ≤ 4*19^E+2 by omega).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
