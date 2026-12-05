import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-! A finite odd-successor census separates the low valuations of the
smaller repeated prime from the remaining two uniform exponent bounds. -/
namespace OMAWitegTwoSmall
open Finset

theorem support {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (pr : q.Prime) (hd : q∣n) :
    q∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,hd,m.1.2.ne'⟩

theorem component_dvd {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (mem : q∈n.primeFactors) :
    (1+q^(n.factorization q))∣2*n := by
  have h := dvd_prod_of_mem (fun u : ℕ => 1+u^(n.factorization u)) mem
  rw [show (∏ r∈n.primeFactors,(1+r^(n.factorization r)))=2*n from
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.1] at h
  exact h

theorem odd_enters {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (pr : q.Prime) (odd : q≠2) (hd : q∣2*n) :
    q∈n.primeFactors := by
  apply support m pr
  exact (pr.dvd_mul.mp hd).resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))

theorem no_square {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (pr : q.Prime) (odd : q≠2)
    (qw : q≠w) (qz : q≠z) : ¬q^2∣2*n := by
  intro sq
  have q2 : ¬q∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  have ns := ((pr.coprime_iff_not_dvd.mpr q2).pow_left 2).dvd_of_dvd_mul_left sq
  exact (m.2.1 q).mp ⟨pr,odd,ns⟩ |>.elim qw qz

theorem simple {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (pr : q.Prime) (odd : q≠2)
    (qw : q≠w) (qz : q≠z) (mem : q∈n.primeFactors) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd m.1.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  by_contra! ne
  have sq := (pr.pow_dvd_iff_le_factorization m.1.2.ne').mpr (show 2≤n.factorization q by omega)
  exact ((m.2.1 q).mp ⟨pr,odd,sq⟩).elim qw qz

theorem successor {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (pr : q.Prime) (odd : q≠2)
    (qw : q≠w) (qz : q≠z) (mem : q∈n.primeFactors) : q+1=(1+q^(n.factorization q)) := by
  simp [simple m pr odd qw qz mem,Nat.add_comm]

theorem collision {n w z r s q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)))
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (ne : r≠s)
    (qp : q.Prime) (odd : q≠2) (qw : q≠w) (qz : q≠z)
    (rd : q∣(1+r^(n.factorization r))) (sd : q∣(1+s^(n.factorization s))) : False := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have full := Finset.prod_dvd_prod_of_subset _ _ (fun u : ℕ => 1+u^(n.factorization u)) sub
  simp only [Finset.prod_insert (show r∉({s}:Finset ℕ) by simpa using ne),Finset.prod_singleton] at full
  rw [show (∏ u∈n.primeFactors,(1+u^(n.factorization u)))=2*n from
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.1] at full
  exact no_square m qp odd qw qz (by simpa only [pow_two] using (Nat.mul_dvd_mul rd sd).trans full)

theorem saturated {n w z q x : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (large : 2100≤x) (xm : x∈n.primeFactors)
    (sat : q∈([3,5,7,19] : List ℕ)) : ¬q∣(1+x^(n.factorization x)) := by
  have known {r : ℕ} (pr : r.Prime) (rlo : 2<r) (rhi : r<2100)
      (tag : r∈([3,5,7,19,31,223,607] : List ℕ)) :
      r∈n.primeFactors ∧ r+1=(1+r^(n.factorization r)) := by
    have mem := support m pr (m.2.2.2.2.2.1 r tag)
    exact ⟨mem,successor m pr (by omega) (by have := m.2.2.1; omega) (by have := m.2.2.2.2.1; omega) mem⟩
  have fails {r : ℕ} (pr : r.Prime) (rlo : 2<r) (rhi : r<2100)
      (tag : r∈([3,5,7,19,31,223,607] : List ℕ))
      (qp : q.Prime) (qlo : 2<q) (qhi : q<2100) (div : q∣r+1) : ¬q∣(1+x^(n.factorization x)) := by
    obtain ⟨rm,eqn⟩ := known pr rlo rhi tag
    exact collision m rm xm (by omega) qp (by omega) (by have := m.2.2.1; omega)
      (by have := m.2.2.2.2.1; omega) (eqn ▸ div)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sat
  rcases sat with rfl|rfl|rfl|rfl
  · exact fails (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fails (r:=19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fails (r:=223) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fails (r:=607) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem twoPower : 2^15∣11277127330466191314466931769344 := by decide +kernel
theorem label_divides {q : ℕ} (hq : q∈([31,223,607,3967,7933,8191,16381,19423] : List ℕ)) : q∣11277127330466191314466931769344 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel



set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem arithmetic {p : ℕ} (pr : p.Prime) (lo : 2100≤p) (hi : p≤24989)
    (div : p+1∣11277127330466191314466931769344) : p∈([3967, 7933, 8191, 16381, 19423] : List ℕ) := by
  have cert : (List.range 24990).all (fun x => decide
      (x<2100 ∨ 11277127330466191314466931769344%(x+1)≠0 ∨ x∈([3967, 7933, 8191, 16381, 19423] : List ℕ) ∨ x∈([2427, 3567, 3966, 4095, 4855, 6912, 7135, 7932, 7935, 8190, 9711, 13825, 14271, 15865, 15867, 15871, 16380, 16383, 18816, 19422] : List ℕ)))=true := by decide +kernel
  have result := of_decide_eq_true ((List.all_eq_true.mp cert) p (List.mem_range.mpr (by omega)))
  rcases result with low|rem|ok|wrong
  · omega
  · exact (rem (Nat.mod_eq_zero_of_dvd div)).elim
  · exact ok
  · have impossible {k factor : ℕ} (prime : k.Prime) (lo : 1<factor) (hi : factor<k)
        (dvd : factor∣k) : False := by
      rcases (Nat.dvd_prime prime).mp dvd with one|eq <;> omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at wrong
    rcases wrong with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=5) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=5) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=5) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=5) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=59) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=3) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim
    · exact (impossible (factor:=2) pr (by decide) (by decide) (by decide)).elim



/-- A prime whose successor term is available has no new small odd factors
once every smaller ordinary prime has been classified. -/
theorem classify_one {n w z x : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (xp : x.Prime) (xm : x∈n.primeFactors)
    (xlo : 2100≤x) (xhi : x≤w) (succ : x+1∣(1+x^(n.factorization x)))
    (smaller : ∀ q,q.Prime → q∈n.primeFactors → 2100≤q → q<x → q∈([3967,7933,8191,16381,19423] : List ℕ)) :
    x∈([3967,7933,8191,16381,19423] : List ℕ) := by
  have hi := xhi.trans m.2.2.2.1
  apply arithmetic xp xlo hi
  apply (Nat.factorization_le_iff_dvd (by omega) (by decide : 11277127330466191314466931769344≠0)).mp
  intro q
  by_cases div : q∣x+1
  · by_cases qp : q.Prime
    · by_cases two : q=2
      · subst q
        have bound := Nat.ordProj_dvd (x+1) 2
        have powle := Nat.le_of_dvd (by omega : 0<x+1) bound
        change 2^((x+1).factorization 2)≤x+1 at powle
        have lt : (x+1).factorization 2≤15 := by
          by_contra! bad
          have large := Nat.pow_le_pow_right (by decide : 0<2) (show 16≤(x+1).factorization 2 by omega)
          norm_num at large
          omega
        exact lt.trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 11277127330466191314466931769344≠0)).mp twoPower)
      · have even : 2∣x+1 := by
          obtain ⟨k,hk⟩ := xp.odd_of_ne_two (by omega)
          exact ⟨k+1,by omega⟩
        have div2 := (Nat.coprime_primes qp Nat.prime_two |>.mpr two).mul_dvd_of_dvd_of_dvd div even
        have half := Nat.le_of_dvd (by omega : 0<x+1) div2
        have below : q<x := by omega
        have qw : q≠w := by omega
        have qz : q≠z := by have := m.2.2.2.2.1; omega
        have dcomp := div.trans succ
        have qm := odd_enters m qp two (dcomp.trans (component_dvd m xm))
        have inside : q∈([31,223,607,3967,7933,8191,16381,19423] : List ℕ) := by
          by_cases large : 2100≤q
          · have mem := smaller q qp qm large below
            simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
            tauto
          · have opts := m.2.2.2.2.2.2 q qp (Nat.dvd_of_mem_primeFactors qm) (by omega)
            have no : q∉([3,5,7,19] : List ℕ) := fun h => saturated m xlo xm h dcomp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at no
            simp only [List.mem_cons,List.not_mem_nil,or_false]
            tauto
        have powle : (x+1).factorization q≤1 := by
          by_contra! h
          have sq := (qp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr (show 2≤_ by omega)
          exact no_square m qp two qw qz ((sq.trans succ).trans (component_dvd m xm))
        exact powle.trans (qp.factorization_pos_of_dvd (by decide : 11277127330466191314466931769344≠0) (label_divides inside))
    · simp [Nat.factorization_eq_zero_of_not_prime _ qp]
  · simp [Nat.factorization_eq_zero_of_not_dvd div]

theorem smaller_band {n w z q : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (pr : q.Prime)
    (mem : q∈n.primeFactors) (lo : 2100≤q) (small : q<w) : q∈([3967,7933,8191,16381,19423] : List ℕ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have sz := m.2.2.2.1
    have eqn := successor m pr (by omega) (by omega) (by have := m.2.2.2.2.1; omega) mem
    exact classify_one m pr mem lo small.le (by rw [eqn])
      (fun p pp pm pl less => ih p less pp pm pl (less.trans small))

theorem odd_band {n w z : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (odd : Odd (n.factorization w)) : w∈([3967,7933,8191,16381,19423] : List ℕ) := by
  have ⟨wp,_,sq⟩ := (m.2.1 w).mpr (Or.inl rfl)
  have wm := support m wp ((dvd_pow_self w (by decide : 2≠0)).trans sq)
  have div : w+1∣(1+w^(n.factorization w)) := by
    simpa only [one_pow,Nat.add_comm] using odd.nat_add_dvd_pow_add_pow (x:=w) (y:=1)
  exact classify_one m wp wm m.2.2.1 le_rfl div
    (fun _ pp pm pl less => smaller_band m pp pm pl less)

end OMAWitegTwoSmall

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2
open Finset
/-- Eliminate three finite generalized-Fermat seed families by their ordinary prime paths. -/
def H1 : Prop := ∀ n w z t j : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) → 20≤t → z∣Nat.fermatNumber t → z%3=2 →
    j∈([2,4,8] : List ℕ) → (∃ k,n.factorization w=j*(2*k+1)) → False

/-- Bound the binary exponent for the five possible odd-exponent core primes. -/
def H2 : Prop := ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w → Odd (n.factorization w) → w∈([3967,7933,8191,16381,19423] : List ℕ) →
    (∀ q,q.Prime → q∣n → 2100≤q → q<w → q∈([3967,7933,8191,16381,19423] : List ℕ)) → a ≤ A

/-- Bound the binary exponent after excluding the three low even valuations. -/
def H3 : Prop := ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w → 16∣n.factorization w →
    (∀ q,q.Prime → q∣n → 2100≤q → q<w → q∈([3967,7933,8191,16381,19423] : List ℕ)) → a ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  rintro finite ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C,?_⟩
  intro n z w t b
  dsimp only
  intro unit nons rep size envelope h3 h5 h7 h19 h31 h223 h607 small extend lower
    tlo oddb form t25 t30 t36 t77 seed residue zlo wlo whi noBin noZ ledger
  have ctx : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) := by
    refine ⟨unit,?_,wlo,whi,zlo,?_,small⟩
    · intro q
      rw [←rep q]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have band : (∀ q,q.Prime → q∣n → 2100≤q → q<w → q∈([3967,7933,8191,16381,19423] : List ℕ)) := fun q qp qd lo hi =>
    OMAWitegTwoSmall.smaller_band ctx qp (OMAWitegTwoSmall.support ctx qp qd) lo hi
  by_cases o : Odd (n.factorization w)
  · exact (hB n z w t b unit nons rep size envelope h3 h5 h7 h19 h31 h223 h607 small extend lower tlo oddb form t25 t30 t36 t77 seed residue zlo wlo whi noBin noZ ledger o (OMAWitegTwoSmall.odd_band ctx o) band).trans (le_max_left ..)
  · have ex : 16∣n.factorization w := by
      by_contra not16
      let f:=n.factorization w
      have oddtest : f%2≠1 := by
        intro h
        exact o ⟨f/2,by dsimp only [f] at *; omega⟩
      have mod16 : f%16≠0 := fun h => not16 (Nat.dvd_of_mod_eq_zero h)
      have cert := finite n w z t
      by_cases mod4 : f%4=2
      · exact cert 2 ctx tlo seed residue (by decide) ⟨f/4,by change f=_; omega⟩
      by_cases mod8 : f%8=4
      · exact cert 4 ctx tlo seed residue (by decide) ⟨f/8,by change f=_; omega⟩
      exact cert 8 ctx tlo seed residue (by decide) ⟨f/16,by change f=_; omega⟩
    exact (hC n z w t b unit nons rep size envelope h3 h5 h7 h19 h31 h223 h607 small extend lower tlo oddb form t25 t30 t36 t77 seed residue zlo wlo whi noBin noZ ledger ex band).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2
