import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1

/-!
# Fermat divisors of the charge at a clean fork

Follow an increasing chain from the branching prime in the clean-fork balance
of @proxical (PR #55828). Removing the chain gives an odd charge `J` of at
least nine. The fixed-charge hypothesis bounds the smaller of two designated
primes when a complete Fermat number `2^(2^t)+1` divides `J`. The moving-charge
hypothesis bounds the minimum of these two primes and an exterior prime divisor
of `J`. When both designated primes are large, this latter bound confines `J`
to a finite set for each odd core.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

open Finset

/-- In a squarefree product, the prime factors meeting `J` contribute a divisor
of `K!` when every such prime is at most `K`. -/
theorem finite_charge_dvd_factorial {c J K : ℕ} (F : Finset ℕ)
    (prime : ∀ p ∈ F, p.Prime) (charge : J ∣ c * ∏ p ∈ F, p)
    (bounded : ∀ p ∈ F, p ∣ J → p ≤ K) : J ∣ c * K.factorial := by
  let A := F.filter (fun p => p ∣ J)
  let B := F.filter (fun p => ¬ p ∣ J)
  have split : (∏ p ∈ A, p) * (∏ p ∈ B, p) = ∏ p ∈ F, p :=
    prod_filter_mul_prod_filter_not F (fun p => p ∣ J) id
  have cop : J.Coprime (∏ p ∈ B, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hF, hJ⟩ := mem_filter.mp hp
    exact ((prime p hF).coprime_iff_not_dvd.mpr hJ).symm
  have keep : J ∣ c * ∏ p ∈ A, p := cop.dvd_mul_right.mp (by rwa [mul_assoc, split])
  have subset : A ⊆ Ico 1 (K + 1) := by
    intro p hp
    obtain ⟨hF, hJ⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨(prime p hF).pos, Nat.lt_succ_of_le (bounded p hF hJ)⟩
  have small := prod_dvd_prod_of_subset A (Ico 1 (K + 1)) id subset
  change (∏ p ∈ A, p) ∣ ∏ p ∈ Ico 1 (K + 1), p at small
  rw [prod_Ico_id_eq_factorial] at small
  exact keep.trans (Nat.mul_dvd_mul_left c small)

theorem finite_charge_bound {c J K : ℕ} {F : Finset ℕ} (hc : 0 < c) (_jp : 0 < J)
    (prime : ∀ p ∈ F, p.Prime) (charge : J ∣ c * ∏ p ∈ F, p)
    (bounded : ∀ p ∈ F, p ∣ J → p ≤ K) : J ≤ c * K.factorial :=
  Nat.le_of_dvd (Nat.mul_pos hc (Nat.factorial_pos K))
    (finite_charge_dvd_factorial F prime charge bounded)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

/-- The odd charge divides the whole residual odd-side budget after the common
power-of-two exponent is removed. -/
theorem odd_charge_dvd {c J U m : ℕ} {L D : Finset ℕ} (jOdd : Odd J)
    (ledger : J*U*(∏s∈L,(1+s)) = 2^(m+1)*c*(∏s∈L\D,s)) :
    J ∣ c*(∏s∈L\D,s) := by
  apply (jOdd.coprime_two_right.pow_right (m+1)).dvd_of_dvd_mul_left
  rw [← Nat.mul_assoc,← ledger]
  exact (dvd_mul_right J U).trans (dvd_mul_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

/-- At a fixed charge divisible by a complete Fermat number, bound the smaller designated prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) →
    ∀ J : ℕ, (∃ t : ℕ, (2^(2^t)+1) ∣ J) → ∃ B : ℕ, ∀ (L D : Finset ℕ) (m d : ℕ),
      let U := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
      let y := ∏ s ∈ D, s
      9 ≤ J → Odd J → D ⊆ L → 3 ≤ D.card → (∀ s ∈ L, s.Prime ∧ 3 ≤ s ∧ ¬s ∣ c) →
      (2*y-1).Prime → 0 < m → J*y=2^m+d → J<2*d → d ≤ J →
      J*U*(∏ s ∈ L, (1+s)) = 2^(m+1)*c*(∏ s ∈ L\D, s) →
      ∀ p ∈ D, ∀ r ∈ D, p≠r → min p r ≤ B

/-- For a moving charge, simultaneously bound the smaller designated prime
    and an exterior prime divisor of the charge. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) →
    ∃ K : ℕ, ∀ (J : ℕ) (L D : Finset ℕ) (m d : ℕ),
      let U := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
      let y := ∏ s ∈ D, s
      9 ≤ J → Odd J → D ⊆ L → 3 ≤ D.card → (∀ s ∈ L, s.Prime ∧ 3 ≤ s ∧ ¬s ∣ c) →
      (2*y-1).Prime → 0 < m → J*y=2^m+d → J<2*d → d ≤ J →
      J*U*(∏ s ∈ L, (1+s)) = 2^(m+1)*c*(∏ s ∈ L\D, s) →
      ∀ p ∈ D, ∀ r ∈ D, p≠r → ∀ ℓ ∈ L\D, ℓ ∣ J → min (min p r) ℓ ≤ K

/-- The moving bound forces the charge to divide the core times the product
    of small exterior primes whenever both designated primes are large.
    The fixed bounds can then be maximized over a finite interval. -/
theorem stripped_uniform (fixed : H1) (moving : H2) {c : ℕ} (co : Odd c)
    (thick : ∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) :
    ∃ B : ℕ, ∀ (J : ℕ) (L D : Finset ℕ) (m d : ℕ),
      let U := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
      let y := ∏ s ∈ D, s
      9 ≤ J → Odd J → D ⊆ L → 3 ≤ D.card → (∀ s ∈ L, s.Prime ∧ 3 ≤ s ∧ ¬s ∣ c) →
      (2*y-1).Prime → 0 < m → J*y=2^m+d → J<2*d → d ≤ J →
      J*U*(∏ s ∈ L, (1+s)) = 2^(m+1)*c*(∏ s ∈ L\D, s) →
      ((3 ∣ J ∨ ∃ t : ℕ, (2^(2^t)+1) ∣ J) ∨ ∀ s ∈ D, s ≤ 2^((J-1)/2)+1) →
      ∀ p ∈ D, ∀ r ∈ D, p≠r → min p r ≤ B := by
  classical
  let b (J : ℕ) := if h : (∃ t : ℕ, (2^(2^t)+1) ∣ J) then (fixed c co thick J h).choose else 0
  obtain ⟨K,third⟩ := moving c co thick
  let charges := range (c*K.factorial+1)
  let capJ (J : ℕ) := max (b J) (2^((J-1)/2)+1)
  refine ⟨max K (charges.sup capJ),?_⟩
  intro J L D m d U y jlo jo ds size primes fork mp rounding half cap ledger separate p hp r hr different
  by_cases small : min p r ≤ K
  · exact small.trans (le_max_left ..)
  have priced := third J L D m d jlo jo ds size primes fork mp rounding half cap ledger p hp r hr different
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.odd_charge_dvd jo ledger
  have bounded : J ≤ c*K.factorial := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.finite_charge_bound co.pos (by omega : 0 < J)
    (fun s hs => (primes s (mem_sdiff.mp hs).1).1) budget
    (fun s hs div => by have := priced s hs div; omega)
  have inRange : J ∈ charges := mem_range.mpr (by omega)
  have atJ : min p r ≤ capJ J := by
    rcases separate with active | explicitBound
    · have divides : ∃ t : ℕ, (2^(2^t)+1) ∣ J := by
        rcases active with three | factor
        · exact ⟨0, by simpa only [pow_zero,pow_one] using three⟩
        · exact factor
      have bh := (fixed c co thick J divides).choose_spec L D m d jlo jo ds size primes
        fork mp rounding half cap ledger p hp r hr different
      have bg : min p r ≤ b J := by simpa only [b,dif_pos divides] using bh
      exact bg.trans (le_max_left ..)
    · exact ((min_le_left p r).trans (explicitBound p hp)).trans (le_max_right ..)
  exact (atJ.trans (le_sup (f:=capJ) inRange)).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- Transfer the uniform stripped bound to every clean ordinary fork. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

/-- Turn an extraction result for a physical fork into the required
    cardinality estimate. The exceptional fixed-core terminal is absorbed
    in the bound before the physical row is chosen. -/
theorem apply_strip (fixed : H1) (moving : H2)
    (extract : ∀ {a c q : ℕ} (T D : Finset ℕ) (_ : Odd c),
      let U := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
      let u := (1+2^a)*U
      5 ≤ a → q∉T → D⊆T → 3 ≤ D.card →
      insert q T ⊆ Icc 3 u → (∀ s∈insert q T, s.Prime ∧ ¬s∣2^a*c) →
      1+q=2*(∏ s∈D,s) →
      (∃ w∈T, ∃ z∈T, q < w ∧ w < z ∧ q∣1+w ∧ w∣1+z) →
      u*(∏s∈T,(1+s))=2^a*c*q*(∏s∈T\D,s) →
      (∀ s∈D, s ≤ U) ∨ ∃ (J : ℕ) (L : Finset ℕ) (m d : ℕ),
        9 ≤ J ∧ Odd J ∧ D ⊆ L ∧ (∀ s ∈ L, s.Prime ∧ 3 ≤ s ∧ ¬ s ∣ c) ∧ 0 < m ∧
        J*(∏ s∈D,s)=2^m+d ∧ J<2*d ∧ d ≤ J ∧
        J*U*(∏s∈L,(1+s))=2^(m+1)*c*(∏s∈L\D,s) ∧
        ((3 ∣ J ∨ ∃ t : ℕ, (2^(2^t)+1) ∣ J) ∨ ∀ s ∈ D, s ≤ 2^((J-1)/2)+1)) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1.H1 := by
  intro c co thick
  let U := ∏z∈c.primeFactors,(1+z^c.factorization z)
  obtain ⟨B,smallPair⟩ := stripped_uniform fixed moving co thick
  refine ⟨max U B,?_⟩
  intro a q T D u ha qout subset size inside info fork path balance
  have pulled := extract T D co ha qout subset size inside info fork path balance
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨pD,largeP⟩ := mem_filter.mp hp
  obtain ⟨rD,largeR⟩ := mem_filter.mp hr
  by_contra ne
  rcases pulled with low | ⟨J,L,m,d,jlo,jo,ds,primes,mp,rounding,half,cap,ledger,separate⟩
  · have := low p pD
    change p ≤ U at this
    exact (not_lt_of_ge (this.trans (le_max_left U B))) largeP
  · have qp := (info q (mem_insert_self q T)).1
    have primeY : (2*(∏s∈D,s)-1).Prime := by rwa [←fork,Nat.add_sub_cancel_left]
    have bound := smallPair J L D m d jlo jo ds size primes primeY mp rounding half cap ledger separate
      p pD r rD ne
    exact (not_lt_of_ge bound) (lt_min ((le_max_right U B).trans_lt largeP)
      ((le_max_right U B).trans_lt largeR))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- The squarefree-product lemma in the ancestor counts each simple prime once.
This is the supplier alternative from the parent of #55828 for a general balance. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal
open Finset

theorem supplier_increases {S : Finset ℕ} {b p y : ℕ}
    (spec : ∀ s ∈ S, s.Prime ∧ ¬s ∣ b) (lo : ∀ s ∈ S, 3 ≤ s)
    (hp : p ∈ S) (hy : y ∈ S) (dvd : p ∣ 1+y) : p < y := by
  have pp := (spec p hp).1
  have yp := (spec y hy).1
  have oddp := pp.odd_of_ne_two (by have := lo p hp; omega)
  have oddy := yp.odd_of_ne_two (by have := lo y hy; omega)
  have twod : 2 ∣ 1+y := by simpa [Nat.add_comm] using even_iff_two_dvd.mp oddy.add_one
  have twice := Nat.le_of_dvd (by omega : 0 < 1+y)
    ((Nat.coprime_two_left.mpr oddp).mul_dvd_of_dvd_of_dvd twod dvd)
  have := pp.two_le
  omega

theorem one_supplier {S : Finset ℕ} {b u p : ℕ}
    (spec : ∀ s ∈ S, s.Prime ∧ ¬s ∣ b) (lo : ∀ s ∈ S, 3 ≤ s)
    (balance : u*(∏ s ∈ S, (1+s)) = 2*b*(∏ s ∈ S, s)) (hp : p ∈ S) :
    (p ∣ u ∧ ∀ y ∈ S, ¬p ∣ 1+y) ∨ (¬p ∣ u ∧ ∃! y, y ∈ S ∧ p < y ∧ p ∣ 1+y) := by
  classical
  have pp := (spec p hp).1
  have notTwo : ¬p ∣ 2 := fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    have := lo p hp
    omega
  have cop := (pp.coprime_iff_not_dvd.mpr notTwo).mul_right
    (pp.coprime_iff_not_dvd.mpr (spec p hp).2)
  have no : ¬p^2 ∣ u*(∏ s ∈ S, (1+s)) := by
    rw [balance]
    intro square
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes
      (fun s hs => (spec s hs).1) pp ((cop.pow_left 2).dvd_of_dvd_mul_left square)
  by_cases du : p ∣ u
  · refine Or.inl ⟨du,?_⟩
    intro y hy dy
    apply no
    rw [pow_two]
    exact mul_dvd_mul du (dy.trans (dvd_prod_of_mem (fun s => 1+s) hy))
  · refine Or.inr ⟨du,?_⟩
    have d : p ∣ u*(∏ s ∈ S, (1+s)) := balance ▸
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun s => s) hp) _
    obtain ⟨y,hy,dy⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp ((pp.dvd_mul.mp d).resolve_left du)
    refine ⟨y,⟨hy,supplier_increases spec lo hp hy dy,dy⟩,?_⟩
    rintro z ⟨hz,_,dz⟩
    by_contra ne
    have dz' := dz.trans (dvd_prod_of_mem (fun s => 1+s) (mem_erase.mpr ⟨ne,hz⟩ : z∈S.erase y))
    apply no
    apply dvd_mul_of_dvd_right _ u
    rw [pow_two, ← mul_prod_erase S (fun s => 1+s) hy]
    exact mul_dvd_mul dy dz'

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal

/- Increasing supplier paths inside a finite clean-fork row. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal
open Finset

/-- Iterating the unique supplier terminates at a prime supplied by the
external factor. The first two edges can be prescribed. -/
theorem path_to_supplier {S : Finset ℕ} {u q w z : ℕ}
    (bounds : ∀ x∈S, 0 < x ∧ x ≤ u)
    (source : ∀ x∈S, (x∣u ∧ ∀y∈S,¬x∣1+y) ∨
      (¬x∣u ∧ ∃! y,y∈S ∧ x < y ∧ x∣1+y))
    (hq : q∈S) (hw : w∈S) (hz : z∈S)
    (qw : q < w) (wz : w < z) (dq : q∣1+w) (dw : w∣1+z) :
    ∃ L : ℕ, ∃ f : ℕ → ℕ,
      2 ≤ L ∧ f 0=q ∧ f 1=w ∧ f 2=z ∧ (∀i ≤ L,f i∈S) ∧
      (∀i < L,2≤(1+f (i+1))/f i ∧ 1+f (i+1)=((1+f (i+1))/f i)*f i) ∧
      (∀i j, i < j → j ≤ L → f i < f j) ∧ f L∣u := by
  classical
  let next (x : ℕ) :=
    if h : ∃ y, y∈S ∧ x < y ∧ x∣1+y then h.choose else x
  have stays (x : ℕ) (hx : x∈S) : next x∈S := by
    dsimp only [next]
    split
    next h => exact h.choose_spec.1
    next => exact hx
  have force {x y : ℕ} (hx : x∈S) (hy : y∈S) (lt : x < y) (hd : x∣1+y) :
      next x=y ∧ ¬x∣u := by
    rcases source x hx with term | ⟨ext,one⟩
    · exact False.elim (term.2 y hy hd)
    · have h : ∃ y, y∈S ∧ x < y ∧ x∣1+y := ⟨y,hy,lt,hd⟩
      exact ⟨by simpa only [next,dif_pos h] using one.unique h.choose_spec ⟨hy,lt,hd⟩,ext⟩
  have edge (x : ℕ) (hx : x∈S) (nonterm : ¬x∣u) : x < next x ∧ x∣1+next x := by
    obtain ⟨_,one⟩ := (source x hx).resolve_left (fun h => nonterm h.1)
    obtain ⟨y,hy,lt,hd⟩ := one.exists
    rw [(force hx hy lt hd).1]
    exact ⟨lt,hd⟩
  let f (i : ℕ) := next^[i] q
  have zero : f 0=q := rfl
  have succ (i : ℕ) : f (i+1)=next (f i) := Function.iterate_succ_apply' next i q
  have one : f 1=w := (succ 0).trans (force hq hw qw dq).1
  have two : f 2=z := by rw [succ 1,one,(force hw hz wz dw).1]
  have inside (i : ℕ) : f i∈S := by
    induction i with
    | zero => exact hq
    | succ i ih => rw [succ]; exact stays _ ih
  have stop : ∃ i, f i∣u := by
    by_contra! absent
    have growth (i : ℕ) : f i < f (i+1) := (succ i).symm ▸ (edge _ (inside i) (absent i)).1
    have lb (i : ℕ) : i ≤ f i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have := growth i; omega
    have := lb (u+1)
    have := (bounds _ (inside (u+1))).2
    omega
  let L := Nat.find stop
  have final : f L∣u := Nat.find_spec stop
  have early {i : ℕ} (hi : i < L) : f i < f (i+1) ∧ f i∣1+f (i+1) := by
    rw [succ]
    exact edge _ (inside i) (Nat.find_min stop hi)
  have twole : 2 ≤ L := by
    by_contra! lt
    rcases (show L=0 ∨ L=1 by omega) with h|h
    · exact (force hq hw qw dq).2 (by simpa only [h,zero] using final)
    · exact (force hw hz wz dw).2 (by simpa only [h,one] using final)
  refine ⟨L,f,twole,zero,one,two,fun i _ => inside i,?_,?_,final⟩
  · intro i hi
    obtain ⟨lt,hd⟩ := early hi
    have eq := Nat.div_mul_cancel hd
    refine ⟨?_,eq.symm⟩
    by_contra! small
    have bad := Nat.mul_le_mul_right (f i) (show (1+f (i+1))/f i≤1 by omega)
    rw [eq,one_mul] at bad
    omega
  · intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hij hj
      have step := (early (i := j) (by omega)).1
      by_cases h : i=j
      · simpa only [h] using step
      · exact (ih (by omega) (by omega)).trans step

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal

/- The actual increasing supplier path through two given ancestors in the
clean-fork row of @proxical's reduction #55828. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal
open Finset

/-- Recover the full balance and extend the two given ancestors to the
terminal source. A terminal in the fixed odd core bounds every branch prime. -/
theorem clean_terminal_path {a c q w z : ℕ} (T D : Finset ℕ)
    (hqT : q ∉ T) (sub : D ⊆ T) :
    let σ := ∏ l∈c.primeFactors,(1+l^c.factorization l)
    let u := (1+2^a)*σ
    let S := insert q T
    S ⊆ Icc 3 u → (∀s∈S,s.Prime ∧ ¬s∣2^a*c) →
    1+q=2*(∏s∈D,s) →
    w∈T → z∈T → q < w → w < z → q∣1+w → w∣1+z →
    u*(∏s∈T,(1+s))=2^a*c*q*(∏s∈T\D,s) →
    ∃ L : ℕ, ∃ f : ℕ → ℕ,
      2 ≤ L ∧ f 0=q ∧ f 1=w ∧ f 2=z ∧ (∀i ≤ L,f i∈S) ∧
      (∀i < L,2≤(1+f (i+1))/f i ∧ 1+f (i+1)=((1+f (i+1))/f i)*f i) ∧
      (∀i j, i < j → j ≤ L → f i < f j) ∧
      ((f L∣σ ∧ ∀r∈D,r≤σ) ∨ (¬f L∣σ ∧ f L∣2^a+1)) := by
  classical
  intro σ u S interval spec fork hw hz qw wz dq dw clean
  have hq : q∈S := mem_insert_self q T
  have full : u*(∏s∈S,(1+s))=2*(2^a*c)*(∏s∈S,s) := by
    change u*(∏s∈insert q T,(1+s))=2*(2^a*c)*(∏s∈insert q T,s)
    rw [prod_insert hqT, prod_insert hqT, fork,
      ← prod_sdiff (f := fun s : ℕ => s) sub]
    calc
      _ = (u*(∏s∈T,(1+s)))*(2*(∏s∈D,s)) := by ac_rfl
      _ = _ := by rw [clean]; ac_rfl
  have lo (s : ℕ) (hs : s∈S) := (mem_Icc.mp (interval hs)).1
  obtain ⟨L,f,L2,fq,fw,fz,inside,edge,mono,term⟩ :=
    path_to_supplier (S := S) (u := u)
      (fun s hs => ⟨by have := lo s hs; omega,(mem_Icc.mp (interval hs)).2⟩)
      (fun _ hs => one_supplier spec lo full hs) hq
      (mem_insert_of_mem hw) (mem_insert_of_mem hz) qw wz dq dw
  refine ⟨L,f,L2,fq,fw,fz,inside,edge,mono,?_⟩
  by_cases hσ : f L∣σ
  · refine Or.inl ⟨hσ,?_⟩
    intro r hr
    have Dpos : 0<∏s∈D,s := prod_pos fun s hs => (spec s (mem_insert_of_mem (sub hs))).1.pos
    have small := Nat.le_of_dvd Dpos (dvd_prod_of_mem (fun s : ℕ => s) hr)
    have start := mono 0 L (by omega) le_rfl
    rw [fq] at start
    have σpos : 0<σ := prod_pos fun _ _ => Nat.add_pos_left Nat.one_pos _
    have last := Nat.le_of_dvd σpos hσ
    omega
  · refine Or.inr ⟨hσ,?_⟩
    have prime := (spec _ (inside L le_rfl)).1
    have div := (prime.dvd_mul.mp term).resolve_right hσ
    simpa only [Nat.add_comm 1] using div

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal

/- Integer products and endpoint corrections along a finite sequence of divisibility edges. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

theorem affine_correction_succ (g : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n+1+1), ∏ j ∈ Ico i (n+1), g j) =
      (∑ i ∈ range (n+1), ∏ j ∈ Ico i n, g j) * g n + 1 := by
  rw [sum_range_succ, Ico_self, prod_empty, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact prod_Ico_succ_top (Nat.le_of_lt_succ (mem_range.mp hi)) g

theorem affine_chain_products {x g : ℕ → ℕ} {n : ℕ}
    (edge : ∀ j < n, 1 + x (j+1) = g j * x j) :
    (∏ j ∈ range n, (1+x (j+1))) = (∏ j ∈ range n, g j) * (∏ j ∈ range n, x j) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j hj => edge j (mem_range.mp hj)

theorem affine_chain_ratio {x g : ℕ → ℕ} {n : ℕ}
    (edge : ∀ j < n, 1 + x (j+1) = g j * x j) :
    x n * (∏ j ∈ range (n+1), (1+x j)) =
      (1+x 0) * (∏ j ∈ range n, g j) * (∏ j ∈ range (n+1), x j) := by
  rw [prod_range_succ' (fun j => 1+x j) n, prod_range_succ x n, affine_chain_products edge]
  ac_rfl

/-- The correction is the sum of the suffix products of the edge multipliers, including
the empty product. The integer product identity also covers the zero-edge case. -/
theorem affine_chain {x g : ℕ → ℕ} {n : ℕ}
    (edge : ∀ j < n, 1 + x (j+1) = g j * x j)
    (grow : ∀ j < n, 2 ≤ g j) :
    let H := ∏ j ∈ range n, g j
    let C := ∑ i ∈ range (n+1), ∏ j ∈ Ico i n, g j
    x n + C = (1+x 0)*H ∧ H ≤ C ∧ C < 2*H ∧
      x n * (∏ j ∈ range (n+1), (1+x j)) = (1+x 0)*H*(∏ j ∈ range (n+1), x j) := by
  induction n with
  | zero => simp [Nat.add_comm, Nat.mul_comm]
  | succ n ih =>
    obtain ⟨he, hl, hu, _⟩ := ih (fun j hj => edge j (Nat.lt_succ_of_lt hj))
      (fun j hj => grow j (Nat.lt_succ_of_lt hj))
    dsimp only
    refine ⟨?_, ?_, ?_, affine_chain_ratio edge⟩ <;>
      rw [affine_correction_succ, prod_range_succ g]
    · calc
        _ = (1+x (n+1)) + (∑ i ∈ range (n+1), ∏ j ∈ Ico i n, g j)*g n := by omega
        _ = (x n + (∑ i ∈ range (n+1), ∏ j ∈ Ico i n, g j))*g n := by
          rw [edge n n.lt_succ_self]
          ring
        _ = _ := by rw [he]; ring
    · exact (Nat.mul_le_mul_right (g n) hl).trans (Nat.le_succ _)
    · have a := Nat.mul_le_mul_right (g n) hu
      have b := grow n n.lt_succ_self
      nlinarith only [a,b]

theorem affine_chain_seed {x g : ℕ → ℕ} {n t p r : ℕ}
    (seed : 1 + x 0 = 2*t*p*r)
    (edge : ∀ j < n, 1 + x (j+1) = g j * x j)
    (grow : ∀ j < n, 2 ≤ g j) :
    let H := ∏ j ∈ range n, g j
    ∃ C : ℕ, x n + C = 2*t*H*p*r ∧ H ≤ C ∧ C < 2*H ∧
      x n * (∏ j ∈ range (n+1), (1+x j)) = (2*t*p*r)*H*(∏ j ∈ range (n+1), x j) := by
  obtain ⟨eq,lo,hi,rat⟩ := affine_chain edge grow
  refine ⟨_, ?_, lo, hi, ?_⟩
  · rw [eq,seed]
    ac_rfl
  · simpa only [seed] using rat

theorem affine_chain_price_bound {C H t : ℕ} (upper : C < 2*H) (ht : 3 ≤ t) :
    3*(C+1) ≤ 2*t*H := by
  calc
    _ ≤ 3*(2*H) := Nat.mul_le_mul_left 3 upper
    _ ≤ t*(2*H) := Nat.mul_le_mul_right (2*H) ht
    _ = _ := by ring

/-- On an increasing chain starting at `q`, every subsequent vertex lies outside
the distinguished lower children. -/
theorem affine_chain_support {x : ℕ → ℕ} {n q : ℕ} {T D : Finset ℕ}
    (start : x 0 = q) (ordered : ∀ i j, i < j → j ≤ n → x i < x j)
    (members : ∀ j ≤ n, x j ∈ insert q T) (low : ∀ d ∈ D, d ≤ q) :
    Set.InjOn (fun j => x (j+1)) (range n : Set ℕ) ∧
      (range n).image (fun j => x (j+1)) ⊆ T \ D := by
  constructor
  · intro i hi j hj eq
    have iBound := mem_range.mp hi
    have jBound := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((ordered (i+1) (j+1) (by omega) (by omega)).ne eq).elim
    · exact h
    · exact ((ordered (j+1) (i+1) (by omega) (by omega)).ne eq.symm).elim
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    have endBound : i+1 ≤ n := mem_range.mp hi
    have after : q < x (i+1) := start ▸ ordered 0 (i+1) (by omega) endBound
    have mem := (mem_insert.mp (members _ endBound)).resolve_left after.ne'
    exact mem_sdiff.mpr ⟨mem, fun h => (Nat.not_lt_of_ge (low _ h)) after⟩

/-- Cancel precisely the chain vertices after the distinguished initial factor `x 0`.
In the fork balance, `L` is `T` and `R` is `T \ D`. -/
theorem affine_chain_cancel {x g : ℕ → ℕ} {n A K : ℕ} {L R : Finset ℕ}
    (edge : ∀ j < n, 1 + x (j+1) = g j * x j)
    (pos : ∀ j < n, 0 < x j)
    (inj : Set.InjOn (fun j => x (j+1)) (range n : Set ℕ))
    (inL : (range n).image (fun j => x (j+1)) ⊆ L)
    (inR : (range n).image (fun j => x (j+1)) ⊆ R)
    (raw : A*(∏ s ∈ L, (1+s)) = K*x 0*(∏ s ∈ R, s)) :
    let S := (range n).image (fun j => x (j+1))
    A * (∏ j ∈ range n, g j) * (∏ s ∈ L \ S, (1+s)) =
      K * x n * (∏ s ∈ R \ S, s) := by
  intro S
  let P := ∏ j ∈ range n, x j
  have pp : 0 < P := prod_pos fun j hj => pos j (mem_range.mp hj)
  have plus : (∏ s ∈ S, (1+s)) = (∏ j ∈ range n, g j)*P :=
    (prod_image (f:=fun s : ℕ => 1+s) inj).trans (affine_chain_products edge)
  have count : x 0 * (∏ s ∈ S, s) = P*x n := by
    rw [prod_image (f:=fun s : ℕ => s) inj, mul_comm, ← prod_range_succ' x n, prod_range_succ x n]
  rw [← prod_sdiff (f:=fun s : ℕ => 1+s) inL,
      ← prod_sdiff (f:=fun s : ℕ => s) inR] at raw
  apply Nat.eq_of_mul_eq_mul_left pp
  calc
    _ = A*((∏ s ∈ L \ S, (1+s))*((∏ j ∈ range n, g j)*P)) := by ac_rfl
    _ = A*((∏ s ∈ L \ S, (1+s))*(∏ s ∈ S, (1+s))) := by rw [plus]
    _ = K*x 0*((∏ s ∈ R \ S, s)*(∏ s ∈ S, s)) := raw
    _ = K*(∏ s ∈ R \ S, s)*(x 0*(∏ s ∈ S, s)) := by ac_rfl
    _ = _ := by rw [count]; ac_rfl

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- Apply integer telescoping directly to the products of a clean fork. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

theorem affine_chain_cancel_fork {x g : ℕ → ℕ} {n q A K : ℕ} {T D : Finset ℕ}
    (sub : D ⊆ T) (positive : ∀ s ∈ insert q T, 0 < s)
    (fork : 1+q = 2*(∏ s ∈ D, s)) (start : x 0 = q)
    (ordered : ∀ i j, i < j → j ≤ n → x i < x j)
    (members : ∀ j ≤ n, x j ∈ insert q T)
    (edge : ∀ j < n, 1+x (j+1) = g j*x j)
    (raw : A*(∏ s ∈ T, (1+s)) = K*q*(∏ s ∈ T \ D, s)) :
    let S := (range n).image (fun j => x (j+1))
    A * (∏ j ∈ range n, g j) * (∏ s ∈ T \ S, (1+s)) =
      K * x n * (∏ s ∈ (T \ D) \ S, s) := by
  have dpos : 0 < ∏ s ∈ D, s := prod_pos fun s hs => positive s (mem_insert_of_mem (sub hs))
  have low (d : ℕ) (hd : d ∈ D) : d ≤ q := by
    have := Nat.le_of_dvd dpos (dvd_prod_of_mem (fun s : ℕ => s) hd)
    omega
  obtain ⟨inj, rem⟩ := affine_chain_support start ordered members low
  apply affine_chain_cancel edge (fun j hj => positive _ (members j hj.le)) inj
    (rem.trans sdiff_subset) rem
  simpa only [start] using raw

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- Rounding the product of the children against a single power of two after
following the ordinary ancestors all the way to a binary seed. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- The effective exponent loses precisely the binary part of the path
multipliers and the factor of two at the fork. The strict half-interval for
the remainder removes some odd cofactor classes altogether. -/
theorem terminal_rounding {a b u h H W C y : ℕ} (hp : 0 < h) (up : 0 < u)
    (y3 : 3 ≤ y) (seed : 2^a+1=u*W) (path : W+C=2*H*y)
    (lo : H ≤ C) (hi : C<2*H) (binary : H=2^b*h) :
    let J := u*h
    ∃ (m d : ℕ), a=b+1+m ∧ 0 < m ∧ 0 < d ∧ J<2*d ∧ d ≤ J ∧
      J*y=2^m+d ∧ 2^(b+1)*d=1+u*C ∧ y=2^m/J+1 := by
  intro J
  have bh : 2^b ≤ H := by rw [binary]; simpa using Nat.mul_le_mul_left (2^b) hp
  have heavy : 4*H ≤ W := by nlinarith only [path,hi,Nat.mul_le_mul_left (2*H) y3]
  have WN : W ≤ 2^a+1 := by rw [seed]; simpa using Nat.mul_le_mul_right W up
  have ha : b+1 < a := by
    by_contra! bad
    have powers := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    rw [pow_succ] at powers
    have bn := Nat.two_pow_pos b
    omega
  let m := a-(b+1)
  have full : a=b+1+m := by dsimp [m]; omega
  have mp : 0 < m := by dsimp [m]; omega
  let B := 2^(b+1)
  have bp : 0 < B := Nat.two_pow_pos _
  have base : B*2^m=2^a := by dsimp [B]; rw [←pow_add,←full]
  have product : B*(J*y)=2^a+1+u*C := calc
    _ = u*(2*H*y) := by dsimp [B,J]; rw [binary,pow_succ]; ring
    _ = _ := by rw [←path,seed]; ring
  have strict : 2^m < J*y := Nat.lt_of_mul_lt_mul_left (by
    calc B*2^m = 2^a := base
         _ < B*(J*y) := by rw [product]; omega)
  let d := J*y-2^m
  have dp : 0 < d := Nat.sub_pos_of_lt strict
  have decomp : 2^m+d=J*y := Nat.add_sub_of_le strict.le
  have correction : B*d=1+u*C := by
    have eq := congrArg (fun j : ℕ => B*j) decomp
    change B*(2^m+d)=B*(J*y) at eq
    rw [Nat.mul_add,base,product] at eq
    omega
  have scale : B*J=2*(u*H) := by dsimp [B,J]; rw [binary,pow_succ]; ring
  have half : J<2*d := Nat.lt_of_mul_lt_mul_left (by
    calc B*J = 2*(u*H) := scale
         _ < 2*(B*d) := by rw [correction]; have := Nat.mul_le_mul_left u lo; omega
         _ = B*(2*d) := by ring)
  have dcap : d ≤ J := Nat.le_of_mul_le_mul_left (by
    rw [correction,scale]
    have h := Nat.mul_lt_mul_of_pos_left hi up
    rw [show u*(2*H)=2*(u*H) by ring] at h
    omega) bp
  have jp : 0 < J := Nat.mul_pos up hp
  have upper : 2^m/J < y := (Nat.div_lt_iff_lt_mul jp).mpr (by rwa [Nat.mul_comm] at strict)
  have lower : y-1≤2^m/J := (Nat.le_div_iff_mul_le jp).mpr (by
    have h : (y-1)*J+J=J*y := by
      calc _ = J*((y-1)+1) := by ring
           _ = J*y := by rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]
    omega)
  exact ⟨m,d,full,mp,dp,half,dcap,decomp.symm,correction,by omega⟩

/-- In the odd case the half-interval has no admissible remainder for J=3. -/
theorem terminal_excludes_three {J y m d : ℕ} (odd : Odd y) (mpos : 0 < m)
    (half : J<2*d) (cap : d ≤ J) (eq : J*y=2^m+d) : J≠3 := by
  rintro rfl
  obtain ⟨k, rfl⟩ := odd
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mpos.ne'
  rw [pow_succ] at eq
  have three : d=3 := by omega
  have hd : 3∣(2:ℕ)^(j+1) := by
    refine ⟨2*k,?_⟩
    rw [pow_succ]
    omega
  have impossible := Nat.prime_three.dvd_of_dvd_pow hd
  norm_num at impossible

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- Cancelling the terminal prime and the dyadic part of the ancestor product retains
the same binary exponent as the rounded product of the fork children. -/
theorem shared_height_ledger {a b m U H P c W Q u h : ℕ}
    (wpos : 0 < W) (seed : 2^a+1=u*W)
    (forked : (1+2^a)*U*H*P=2^a*c*W*Q) (binary : H=2^b*h) (height : a=b+1+m) :
    (u*h)*U*P=2^(m+1)*c*Q := by
  have scaled : 2^b*2^(m+1) = (2:ℕ)^a := by
    rw [←pow_add,height,show b+(m+1)=b+1+m by omega]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos wpos (Nat.two_pow_pos b))
  calc (W*2^b)*((u*h)*U*P) = (u*W)*U*(2^b*h)*P := by ring
       _ = (1+2^a)*U*H*P := by rw [←seed,←binary,Nat.add_comm 1]
       _ = 2^a*c*W*Q := forked
       _ = (W*2^b)*(2^(m+1)*c*Q) := by rw [←scaled]; ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- A terminal Fermat prime larger than three has residue two modulo three.
Its predecessor is a different prime from three, so the multiplier and its
odd part both retain the factor three. -/
theorem terminal_unit_three {a W x g H b h : ℕ}
    (a5 : 5 ≤ a) (seed : W=2^a+1) (wp : W.Prime) (x3 : 3 < x) (xp : x.Prime)
    (edge : g*x=W+1) (mult : g∣H) (split : H=2^b*h) : 3∣h := by
  have power (i : ℕ) : ¬3∣(2:ℕ)^i :=
    fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)
  have large : 3 < W := by
    have : (2:ℕ)^5 ≤ 2^a := Nat.pow_le_pow_right (by decide) a5
    change 32 ≤ 2^a at this
    omega
  have freeW : ¬3∣W := fun d =>
    large.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three wp).mp d)
  have freeX : ¬3∣x := fun d =>
    x3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three xp).mp d)
  have terminal : 3∣W+1 := by have := power a; omega
  have dg : 3∣g := (Nat.prime_three.dvd_mul.mp (edge ▸ terminal)).resolve_right freeX
  exact (Nat.prime_three.dvd_mul.mp (split ▸ dg.trans mult)).resolve_left (power b)

/-- If an external cofactor of one forces a multiple of three into the path
cofactor, the product cannot be one and its factorization at five is forced. -/
theorem terminal_unit_sieve {v h : ℕ} (unit : v=1 → 3∣h) :
    v*h≠1 ∧ (v*h=5 → v=5 ∧ h=1) := by
  constructor
  · intro one
    have hv : v=1 := Nat.dvd_one.mp ⟨h,one.symm⟩
    rw [hv,one_mul] at one
    have := unit hv
    omega
  · intro five
    have vd : v∣5 := ⟨h,five.symm⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp vd with hv|hv
    · have hd := unit hv
      rw [hv,one_mul] at five
      omega
    · rw [hv] at five
      exact ⟨hv,by omega⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- Detect an odd factor of three at the terminal edge of the supplier path. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

/-- The final edge of a prime supplier path contributes a factor of three
to the odd path cofactor when the external cofactor is one. -/
theorem path_unit_three {a n v b h : ℕ} {f g : ℕ → ℕ}
    (a5 : 5 ≤ a) (length : 2 ≤ n) (first : 3 ≤ f 0)
    (prime : ∀i ≤ n,(f i).Prime) (inc : ∀ i j, i < j → j ≤ n → f i < f j)
    (edge : ∀j < n,1+f (j+1)=g j*f j) (seed : 2^a+1=v*f n)
    (split : (∏j∈range n,g j)=2^b*h) (unit : v=1) : 3∣h := by
  have lt : n-1 < n := by omega
  have suc : n-1+1=n := by omega
  have last := edge (n-1) lt
  rw [suc,Nat.add_comm 1] at last
  have endp : f n=2^a+1 := by simpa [unit] using seed.symm
  have big := first.trans_lt (inc 0 (n-1) (by omega) (by omega))
  exact terminal_unit_three a5 endp (prime n le_rfl) big (prime (n-1) (by omega))
    last.symm (dvd_prod_of_mem g (mem_range.mpr lt)) split

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- An odd exponent in a prime alternating geometric quotient must be prime. -/
theorem prime_exponent_of_prime_plus_quotient {b k W : ℕ} (base : 2 ≤ b) (odd : Odd k)
    (prime : W.Prime) (eqn : (b+1)*W=b^k+1) : k.Prime := by
  have k2 : 2 ≤ k := by
    obtain ⟨l,hl⟩ := odd
    by_contra! small
    have one : k=1 := by omega
    have impossible : W=1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b+1)
      (by simpa [one] using eqn : (b+1)*W=(b+1)*1)
    exact prime.ne_one impossible
  by_contra composite
  obtain ⟨u,ud,u2,uk⟩ := (Nat.not_prime_iff_exists_dvd_lt k2).mp composite
  obtain ⟨v,eq⟩ := ud
  have uvOdd : Odd u ∧ Odd v := Nat.odd_mul.mp (eq ▸ odd)
  have first : b+1∣b^u+1 := by simpa using uvOdd.1.nat_add_dvd_pow_add_pow b 1
  have second : b^u+1∣b^k+1 := by
    simpa [eq,pow_mul] using uvOdd.2.nat_add_dvd_pow_add_pow (b^u) 1
  obtain ⟨a,ha⟩ := first
  rw [ha,←eqn] at second
  have ad := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < b+1) second
  have oneLt : b < b^u := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right (by omega : 1 < b) (by omega : 1 < u))
  have small := Nat.pow_lt_pow_right (by omega : 1 < b) uk
  rcases (Nat.dvd_prime prime).mp ad with one|large
  · simp [one] at ha; omega
  · rw [large,eqn] at ha; omega

/-- The external factor five fixes the binary exponent modulo four. -/
theorem five_shift_exponent {a W : ℕ} (eqn : 5*W=2^a+1) :
    a%4=2 ∧ ∃k,Odd k ∧ a=2*k ∧ 5*W=4^k+1 := by
  have cycle (n : ℕ) : 2^(4*n) ≡ 1 [MOD 5] := by
    simpa only [pow_mul,one_pow] using (show 2^4 ≡ 1 [MOD 5] from by decide).pow n
  have reduce : 2^a ≡ 2^(a%4) [MOD 5] := by
    have res := (cycle (a/4)).mul_right (2^(a%4))
    rw [←pow_add,one_mul,show 4*(a/4)+a%4=a by omega] at res
    exact res
  have zero : 2^a+1 ≡ 0 [MOD 5] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eqn.symm⟩
  have valid := (reduce.add_right 1).symm.trans zero
  change (2^(a%4)+1)%5=0 at valid
  have cut : a%4=2 := by
    rcases (by omega : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3) with e|e|e|e
    · norm_num [e] at valid
    · norm_num [e] at valid
    · exact e
    · norm_num [e] at valid
  let k := 2*(a/4)+1
  have split : a=2*k := by dsimp [k]; omega
  exact ⟨cut,k,⟨a/4,rfl⟩,split,by simpa [split,pow_mul] using eqn⟩

theorem four_multiple_add_two_of_five {a : ℕ} (five : 5∣2^a+1) :
    ∃j : ℕ,a=4*j+2 := by
  obtain ⟨W,h⟩ := five
  have cut := (five_shift_exponent h.symm).1
  exact ⟨a/4,by omega⟩

/-- In the terminal five case the half-exponent is an odd prime, including
the small endpoint cases without any extra lower bound on the prime. -/
theorem five_prime_exponent {a W : ℕ} (prime : W.Prime) (eqn : 5*W=2^a+1) :
    a%4=2 ∧ ∃k,Odd k ∧ k.Prime ∧ a=2*k ∧ 5*W=4^k+1 := by
  obtain ⟨cut,k,odd,split,lift⟩ := five_shift_exponent eqn
  exact ⟨cut,k,odd,prime_exponent_of_prime_plus_quotient (by decide : 2≤4) odd prime lift,
    split,lift⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- The two factors of an odd square power of four plus one give a lower
bound on the complementary factor of any prime divisor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

theorem aurifeuillian_factors (j : ℕ) :
    (2:ℕ)^(4*j+2)+1 =
    (2^(2*j+1)+1-2^(j+1))*(2^(2*j+1)+1+2^(j+1)) := by
  have low : (2:ℕ)^(j+1) ≤ 2^(2*j+1)+1 :=
    (Nat.pow_le_pow_right (by decide) (by omega : j+1≤2*j+1)).trans (Nat.le_succ _)
  have first : (2:ℕ)^(4*j+2) = (2^(2*j+1))^2 := by
    rw [←pow_mul, show (2*j+1)*2=4*j+2 by omega]
  have middle : (2:ℕ)^(j+1) * 2^(j+1)= 2*2^(2*j+1) := by
    rw [←pow_add, Nat.mul_comm 2 _,←pow_succ,show j+1+(j+1)=2*j+1+1 by omega]
  rw [first]
  have add := Nat.sub_add_cancel low
  nlinarith only [congrArg (fun n : ℕ => n*(2^(2*j+1)+1+2^(j+1))) add, middle]

/-- A prime divisor can account for only one Aurifeuillian factor. -/
theorem aurifeuillian_cofactor_bound {W v j : ℕ} (pw : W.Prime)
    (eq : v*W=2^(4*j+2)+1) : 2^(2*j+1)+1-2^(j+1) ≤ v := by
  let A := 2^(2*j+1)+1-2^(j+1)
  let B := 2^(2*j+1)+1+2^(j+1)
  have prod : v*W=A*B := eq.trans (aurifeuillian_factors j)
  have ab : A ≤ B := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have wd : W∣A*B := prod ▸ dvd_mul_left W v
  obtain ⟨d,hd⟩|⟨d,hd⟩ := pw.dvd_mul.mp wd
  · have bv : v = d*B := Nat.eq_of_mul_eq_mul_right pw.pos (by rw [prod,hd]; ring)
    have pos : 0 < d := by
      by_contra! bad
      have az : A=0 := by rw [hd,show d=0 by omega,Nat.mul_zero]
      rw [az,zero_mul] at prod
      rw [prod] at eq
      exact Nat.succ_ne_zero _ eq.symm
    exact ab.trans (bv ▸ Nat.le_mul_of_pos_left B pos)
  · have av : v=A*d := Nat.eq_of_mul_eq_mul_right pw.pos (by rw [prod,hd]; ring)
    have pos : 0 < d := by
      by_contra! bad
      have bz : B=0 := by rw [hd,show d=0 by omega,Nat.mul_zero]
      exact (by dsimp [B]; positivity : 0 < B).ne' bz
    exact av ▸ Nat.le_mul_of_pos_right A pos

theorem aurifeuillian_prime_bound {W j : ℕ} (pw : W.Prime)
    (wd : W∣2^(4*j+2)+1) : W ≤ 2^(2*j+1)+1+2^(j+1) := by
  rw [aurifeuillian_factors] at wd
  rcases pw.dvd_mul.mp wd with a|b
  · have small := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+1 ≤ 2*j+1)
    have pos : 0<2^(2*j+1)+1-2^(j+1) := by omega
    exact (Nat.le_of_dvd pos a).trans ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
  · exact Nat.le_of_dvd (by positivity) b

theorem dyadic_cofactor_bound {W v j : ℕ} (pw : W.Prime)
    (eq : v*W=2^(4*j+2)+1) : 2^(2*j) ≤ v := by
  have bound := aurifeuillian_cofactor_bound pw eq
  by_cases zero : j=0
  · simpa [zero] using bound
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+1≤2*j)
    rw [pow_succ] at bound
    omega

theorem five_prime_layer_impossible {k W : ℕ} (ok : Odd k) (hk : 5 ≤ k)
    (pw : W.Prime) (eq : 5*W=4^k+1) : False := by
  obtain ⟨j,rfl⟩ := ok
  have jj : 2 ≤ j := by omega
  have poweq : (4:ℕ)^(2*j+1)=2^(4*j+2) := by
    calc
      _ = ((2:ℕ)^2)^(2*j+1) := rfl
      _ = _ := by rw [←pow_mul,show 2*(2*j+1)=4*j+2 by omega]
  have bound := aurifeuillian_cofactor_bound pw (eq.trans (congrArg (·+1) poweq))
  have four : 4≤(2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0<2) jj
  have expr : (2:ℕ)^(2*j+1)=2^j*2^j*2 := by
    rw [show 2*j+1=(j+j)+1 by omega,pow_succ,pow_add]
  rw [expr,pow_succ] at bound
  have aux : 2^j*2+5<2^j*2^j*2+1 := by nlinarith [Nat.mul_le_mul_right (2^j) four]
  omega

theorem odd_four_quotient_composite {k : ℕ} (ok : Odd k) (hk : 5 ≤ k) :
    ¬ ((4^k+1)/5).Prime := by
  have div : (5:ℕ)∣4^k+1 := by simpa using ok.nat_add_dvd_pow_add_pow 4 1
  intro prime
  exact five_prime_layer_impossible ok hk prime (Nat.mul_div_cancel' div)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- The only prime cofactor after dividing a binary shift by five is thirteen. -/
theorem five_terminal_classification {a W : ℕ} (prime : W.Prime) (eqn : 5*W=2^a+1) :
    a=6 ∧ W=13 := by
  obtain ⟨_,k,odd,split,lift⟩ := five_shift_exponent eqn
  have small : k<5 := by
    by_contra! large
    exact five_prime_layer_impossible odd large prime lift
  obtain ⟨j,jo⟩ := odd
  have low := prime.two_le
  rcases (by omega : k=1 ∨ k=3) with one|three
  · norm_num [one] at lift
    omega
  · norm_num [three] at lift
    omega

theorem five_terminal_impossible {a W : ℕ} (large : 13 < W) (prime : W.Prime)
    (eqn : 5*W=2^a+1) : False := by
  have := (five_terminal_classification prime eqn).2
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- An odd prime divisor of the binary seed admits no odd return exponent for two. -/
theorem no_odd_return {a p t : ℕ} (large : 2 < p) (seed : p∣2^a+1) (odd : Odd t) :
    ¬ (2^t ≡ 1 [MOD p]) := by
  intro ret
  have long : p ∣ (2^a)^t+1 := seed.trans (by
    simpa using odd.nat_add_dvd_pow_add_pow (2^a) 1)
  have back : (2^a)^t ≡ 1 [MOD p] := by
    rw [←pow_mul,Nat.mul_comm a t,pow_mul]
    simpa only [one_pow] using ret.pow a
  have divides : p∣1+1 := Nat.modEq_zero_iff_dvd.mp
    ((back.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr long))
  have := Nat.le_of_dvd (by decide : 0<1+1) divides
  omega

/-- A residual charge either consumes three or contains a genuine odd binary-seed
prime. This excludes whole sets of numbers supported on primes of odd order. -/
theorem charge_binary_alternative {a u h W : ℕ} (age : 0 < a)
    (seed : 2^a+1=u*W) (unit : u=1 → 3∣h) :
    3∣u*h ∨ ∃p, p.Prime ∧ p∣u*h ∧ p∣2^a+1 ∧ ∀t, Odd t → ¬(2^t ≡ 1 [MOD p]) := by
  by_cases one : u=1
  · exact Or.inl (dvd_mul_of_dvd_right (unit one) _)
  · let p := u.minFac
    have pp : p.Prime := Nat.minFac_prime one
    have pu : p∣u := Nat.minFac_dvd _
    have ps : p∣2^a+1 := seed ▸ dvd_mul_of_dvd_left pu W
    have two : p≠2 := by
      rintro eq
      have po : Odd (2^a+1 : ℕ) := (even_two.pow_of_ne_zero age.ne').add_one
      obtain ⟨k,hk⟩ := po
      rw [eq] at ps
      obtain ⟨j,hj⟩ := ps
      omega
    have pl : 2 < p := lt_of_le_of_ne pp.two_le two.symm
    exact Or.inr ⟨p,pp,dvd_mul_of_dvd_left pu _,ps,fun _ ht => no_odd_return pl ps ht⟩

theorem charge_not_seven {a u h W : ℕ} (age : 0 < a)
    (seed : 2^a+1=u*W) (unit : u=1 → 3∣h) : u*h≠7 := by
  intro seven
  rcases charge_binary_alternative age seed unit with three|⟨p,pp,pj,_,ord⟩
  · rw [seven] at three
    exact (by decide : ¬3∣7) three
  · rw [seven] at pj
    have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 7)).mp pj
    exact ord 3 (by decide) (eq ▸ (by decide : 2^3 ≡ 1 [MOD 7]))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-- A nontrivial binary cofactor determines a bounded Fermat number that either supplies
the terminal prime or divides the residual charge in full. -/
theorem fermat_charge {a u h W : ℕ} (age : 0 < a) (up : 0 < u) (hp : 0 < h) (wp : W.Prime)
    (seed : 2^a+1=u*W) (unit : u=1 → 3∣h) :
    3∣u*h ∨ ∃t : ℕ, 2^(t+1) < u*h ∧
      (Nat.fermatNumber t ∣ u*h ∨ W ≤ 2^((u*h-1)/2)+1) := by
  by_cases one : u=1
  · exact Or.inl (dvd_mul_of_dvd_right (unit one) _)
  · obtain ⟨t,b,bo,ageEq⟩ := Nat.exists_eq_two_pow_mul_odd age.ne'
    let p := u.minFac
    have pp : p.Prime := Nat.minFac_prime one
    have pu : p∣u := Nat.minFac_dvd _
    have ps : p∣2^a+1 := seed ▸ dvd_mul_of_dvd_left pu W
    have two : p≠2 := by
      intro same
      rw [same] at ps
      exact ((even_two.pow_of_ne_zero age.ne').add_one : Odd (2^a+1)).not_two_dvd_nat ps
    have ps' : p∣(2^b)^(2^t)+1 := by rw [←pow_mul,Nat.mul_comm b,←ageEq]; exact ps
    obtain ⟨k,rep⟩ := Nat.pow_pow_add_primeFactors_one_lt pp two ps'
    have kp : 1 ≤ k := by
      by_contra! bad
      have zero : k=0 := by omega
      exact pp.ne_one (by simpa only [zero,zero_mul,zero_add] using rep)
    have lb : 2^(t+1) < p := by
      have scaled := Nat.mul_le_mul_right (2^(t+1)) kp
      simp only [one_mul] at scaled
      omega
    have full : 2^(t+1) < u*h :=
      lb.trans_le ((Nat.le_of_dvd up pu).trans (Nat.le_mul_of_pos_right u hp))
    have ft : Nat.fermatNumber t ∣ u*W := by
      rw [←seed,ageEq,pow_mul]
      simpa only [Nat.fermatNumber,one_pow] using bo.nat_add_dvd_pow_add_pow (2^(2^t)) 1
    refine Or.inr ⟨t,full,?_⟩
    by_cases terminal : W∣Nat.fermatNumber t
    · apply Or.inr
      have pos : 0 < Nat.fermatNumber t := by
        have := Nat.three_le_fermatNumber t
        omega
      have small := Nat.le_of_dvd pos terminal
      have exp : 2^t≤(u*h-1)/2 := by rw [pow_succ] at full; omega
      exact small.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) exp) 1)
    · exact Or.inl (dvd_mul_of_dvd_left
        ((wp.coprime_iff_not_dvd.mpr terminal).symm.dvd_of_dvd_mul_right ft) h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- Remove the entire increasing path from the clean fork of @proxical
(#55828). The exponent in the rounding identity also determines the power
of two in the residual unitary balance. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
open Finset

theorem physical_strip_fermat {a c q : ℕ} (T D : Finset ℕ) (_co : Odd c) :
    let U := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
    let u := (1+2^a)*U
    5 ≤ a → q∉T → D⊆T → 3 ≤ D.card →
    insert q T ⊆ Icc 3 u → (∀ s∈insert q T, s.Prime ∧ ¬s∣2^a*c) →
    1+q=2*(∏ s∈D,s) →
    (∃ w∈T, ∃ z∈T, q < w ∧ w < z ∧ q∣1+w ∧ w∣1+z) →
    u*(∏s∈T,(1+s))=2^a*c*q*(∏s∈T\D,s) →
    (∀ s∈D, s ≤ U) ∨ ∃ (J : ℕ) (L : Finset ℕ) (m d : ℕ),
      9 ≤ J ∧ Odd J ∧ D ⊆ L ∧ (∀ s ∈ L, s.Prime ∧ 3 ≤ s ∧ ¬ s ∣ c) ∧ 0 < m ∧
      J*(∏ s∈D,s)=2^m+d ∧ J < 2*d ∧ d ≤ J ∧
      J*U*(∏s∈L,(1+s))=2^(m+1)*c*(∏s∈L\D,s) ∧
      ((3∣J ∨ ∃t : ℕ,(2^(2^t)+1)∣J) ∨ ∀s∈D,s ≤ 2^((J-1)/2)+1) := by
  classical
  intro U u age qout ds count interval spec fork path raw
  obtain ⟨w,hw,z,hz,qw,wz,dq,dw⟩ := path
  obtain ⟨n,f,n2,start,_,_,members,edges,ordered,terminal⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.Terminal.clean_terminal_path T D qout ds interval spec fork hw hz qw wz dq dw raw
  rcases terminal with ⟨_,low⟩ | ⟨_,fromBinary⟩
  · exact Or.inl low
  apply Or.inr
  let g (j : ℕ) := (1+f (j+1))/f j
  let H := ∏j∈range n,g j
  let I := (range n).image (fun j => f (j+1))
  let L := T\I
  let y := ∏s∈D,s
  let W := f n
  have ypos (s : ℕ) (hs : s∈insert q T) := (spec s hs).1.pos
  have smaller (s : ℕ) (hs : s∈insert q T) : 3 ≤ s := (mem_Icc.mp (interval hs)).1
  have y27 : 27 ≤ y := calc
    27 = (3:ℕ)^3 := by decide
    _ ≤ 3^D.card := Nat.pow_le_pow_right (by decide) count
    _ = ∏_s∈D,(3:ℕ) := by simp
    _ ≤ y := prod_le_prod' fun s hs => smaller s (mem_insert_of_mem (ds hs))
  have yodd : Odd y := Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr
    (fun s hs => Nat.coprime_two_left.mpr ((spec s (mem_insert_of_mem (ds hs))).1.odd_of_ne_two
      (by have := smaller s (mem_insert_of_mem (ds hs)); omega))))
  have low (s : ℕ) (hs : s∈D) : s ≤ q := by
    have := Nat.le_of_dvd (show 0 < y by omega) (dvd_prod_of_mem (fun s : ℕ => s) hs)
    change 1+q=2*y at fork
    omega
  have qW : q < W := start ▸ ordered 0 n (by omega) le_rfl
  have Wlarge : 13 < W := by change 1+q=2*y at fork; omega
  have wp := (spec _ (members n le_rfl)).1
  change W.Prime at wp
  obtain ⟨v,sv⟩ := fromBinary
  have seed : 2^a+1=v*W := sv.trans (Nat.mul_comm ..)
  have vo : Odd v := ((even_two.pow_of_ne_zero (show a≠0 by omega)).add_one :
    Odd (2^a+1)).of_dvd_nat ⟨W,seed⟩
  have step (j : ℕ) (hj : j < n) : 1+f (j+1)=g j*f j := (edges j hj).2
  have grow (j : ℕ) (hj : j < n) : 2 ≤ g j := (edges j hj).1
  have Hpos : 0 < H := prod_pos fun j hj => by have := grow j (mem_range.mp hj); omega
  obtain ⟨b,h,ho,binary⟩ := Nat.exists_eq_two_pow_mul_odd Hpos.ne'
  obtain ⟨corr,clow,chigh,_⟩ := affine_chain step grow
  let C := ∑i∈range (n+1), ∏j∈Ico i n,g j
  change W+C=(1+f 0)*H at corr
  have affine : W+C=2*H*y := by rw [corr,start,fork]; dsimp only [y]; ac_rfl
  obtain ⟨m,d,height,mp,_,half,cap,round,_,_⟩ :=
    terminal_rounding ho.pos vo.pos (show 3 ≤ y by omega) seed affine clow chigh binary
  let J := v*h
  have jo : Odd J := vo.mul ho
  have unit : v=1 → 3∣h := path_unit_three age n2 (by rw [start]; exact smaller _ (mem_insert_self ..))
    (fun i hi => (spec _ (members i hi)).1) ordered step seed binary
  have J1 := (terminal_unit_sieve unit).1
  have J3 := terminal_excludes_three yodd mp half cap round
  have J5 : J≠5 := by
    intro five
    obtain ⟨v5,_⟩ := (terminal_unit_sieve unit).2 five
    exact five_terminal_impossible Wlarge wp (by simpa only [v5] using seed.symm)
  have J7 := charge_not_seven (by omega : 0 < a) seed unit
  have nine : 9 ≤ J := by
    change J≠1 at J1
    change J≠3 at J3
    change J≠7 at J7
    obtain ⟨j,hj⟩ := jo
    omega
  have disj : I⊆T\D := (affine_chain_support start ordered members low).2
  have dL : D⊆L := fun s hs => mem_sdiff.mpr ⟨ds hs,fun hi => (mem_sdiff.mp (disj hi)).2 hs⟩
  have Linfo (s : ℕ) (hs : s∈L) : s.Prime ∧ 3 ≤ s ∧ ¬s∣c := by
    have hsT : s∈insert q T := mem_insert_of_mem (mem_sdiff.mp hs).1
    exact ⟨(spec _ hsT).1,smaller _ hsT,fun dc => (spec _ hsT).2
      (dc.trans (Nat.dvd_mul_left c (2^a)))⟩
  have removed := affine_chain_cancel_fork ds ypos fork start ordered members step raw
  have sets : (T\D)\I=L\D := by
    ext s
    simp only [L,mem_sdiff]
    tauto
  change (1+2^a)*U*H*(∏s∈L,(1+s))=2^a*c*W*(∏s∈(T\D)\I,s) at removed
  rw [sets] at removed
  have ledger := shared_height_ledger wp.pos seed removed binary height
  refine ⟨J,L,m,d,nine,jo,dL,Linfo,mp,round,half,cap,ledger,?_⟩
  rcases fermat_charge (by omega : 0 < a) vo.pos ho.pos wp seed unit with d3 | ⟨t,_,hF|capW⟩
  · exact Or.inl (Or.inl d3)
  · exact Or.inl (Or.inr ⟨t,hF⟩)
  · exact Or.inr fun s hs => (low s hs).trans (qW.le.trans capW)



















end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

/- Reduction of the clean fork in PR #55828 to fixed and moving charges. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1.H1 :=
  fun fixed moving => apply_strip fixed moving OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1.physical_strip_fermat

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1_H1_R1
