import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Factorization.Basic

/-!
The products of h members of [m,M] lie in [m^h,M^h]. When M^h < p*m^h,
removing the p-primary factor is injective on these products. In the absence
of a multiplicative relation the number of multisets is therefore bounded by
the count of smooth integers supported on the remaining primes.
-/
namespace OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1

open Finset

/-- The case where two different multisets from the proposed cluster have
the same product. Any such relation involves equally many terms on each side. -/
def H1 : Prop :=
  ∀ n ≥ 1, ∀ k, k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) → ∀ a D : ℕ, a+D<k → ∀ P : Finset ℕ,
    3 < P.card → (∀ p ∈ P, p.Prime ∧ p≤D) →
    (∃ j ∈ Icc a (a+D), n+j+1 ∣ ∏ p ∈ P, p^(Nat.log p D)) →
    let T := (Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)
    ∀ W : Finset ℕ, W ⊆ T → W.card = P.card+1 →
    ∀ p ∈ P, ∀ h : ℕ, 3 ≤ h → (n+(a+D)+1)^h < p*(n+a+1)^h →
      Function.Injective (fun z : Sym W h =>
        ((z : Multiset W).map (fun j => n+j.val+1)).prod)

/-- In these remaining windows, every admissible product count fits into
the smooth integers on one fewer prime. This is a numerical constraint on
the support and endpoints alone. -/
def H2 : Prop :=
  ∀ n ≥ 1, ∀ k, k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) → ∀ a D : ℕ, a+D<k → ∀ P : Finset ℕ,
    3 < P.card → (∀ p ∈ P, p.Prime ∧ p≤D) →
    (∃ j ∈ Icc a (a+D), n+j+1 ∣ ∏ p ∈ P, p^(Nat.log p D)) →
    (∀ p ∈ P, ∀ h : ℕ, 3 ≤ h → (n+(a+D)+1)^h < p*(n+a+1)^h →
      (h+P.card).choose h ≤
        ((Icc 1 ((n+(a+D)+1)^h)).filter (fun v => v.primeFactors ⊆ P.erase p)).card) →
    ((Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)).card ≤ P.card

/-- Two distinct integers with the same complementary part differ by a
factor of at least p. -/
theorem spacing {p x y : ℕ} (hp : 1 < p) (hxy : x < y)
    (he : ordCompl[p] x = ordCompl[p] y) : p*x ≤ y := by
  have hx := Nat.ordProj_mul_ordCompl_eq_self x p
  have hy := Nat.ordProj_mul_ordCompl_eq_self y p
  rw [he] at hx
  have hlt : x.factorization p < y.factorization p := by
    by_contra! hle
    have hm := Nat.mul_le_mul_right (ordCompl[p] y)
      (Nat.pow_le_pow_right (by omega : 0 < p) hle)
    rw [hx,hy] at hm
    omega
  calc
    p*x = p^(x.factorization p+1) * (ordCompl[p] y) := by
      calc
        p*x = p*(p^(x.factorization p) * (ordCompl[p] y)) := congrArg (p * ·) hx.symm
        _ = _ := by rw [pow_succ]; ac_rfl
    _ ≤ p^(y.factorization p) * (ordCompl[p] y) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < p) hlt)
    _ = y := hy

theorem same_in_window {p x y lo hi : ℕ} (hp : 1 < p) (narrow : hi < p*lo)
    (xl : lo ≤ x) (xu : x ≤ hi) (yl : lo ≤ y) (yu : y ≤ hi)
    (he : ordCompl[p] x = ordCompl[p] y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have hb := (Nat.mul_le_mul_left p xl).trans ((spacing hp h he).trans yu)
    omega
  · exact h
  · have hb := (Nat.mul_le_mul_left p yl).trans ((spacing hp h he.symm).trans xu)
    omega

theorem product_bounds {lo hi : ℕ} (hlo : 0 < lo) (P : Finset ℕ) (l : Multiset ℕ)
    (hw : ∀ y ∈ l, lo ≤ y ∧ y ≤ hi ∧ y.primeFactors ⊆ P) :
    lo^l.card ≤ l.prod ∧ l.prod ≤ hi^l.card ∧ l.prod.primeFactors ⊆ P := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    obtain ⟨ha,hb,haP⟩ := hw a (by simp)
    obtain ⟨hl,hh,hlP⟩ := ih (fun y hy => hw y (Multiset.mem_cons_of_mem hy))
    have ha0 : a ≠ 0 := by omega
    have hl0 : l.prod ≠ 0 := (lt_of_lt_of_le (pow_pos hlo _) hl).ne'
    simp only [Multiset.card_cons, Multiset.prod_cons, pow_succ, Nat.primeFactors_mul ha0 hl0]
    exact ⟨by simpa only [mul_comm] using Nat.mul_le_mul ha hl,
      by simpa only [mul_comm] using Nat.mul_le_mul hb hh,
      Finset.union_subset haP hlP⟩

/-- Stars and bars after removing one prime. -/
theorem project_products {W P : Finset ℕ} {lo hi p h : ℕ}
    (v : W → ℕ) (hv : ∀ i, lo ≤ v i ∧ v i ≤ hi ∧ (v i).primeFactors ⊆ P)
    (hlo : 0 < lo) (hp : p.Prime) (hwidth : hi^h < p*lo^h)
    (hinj : Function.Injective (fun z : Sym W h => ((z : Multiset W).map v).prod)) :
    (W.card+h-1).choose h ≤
      ((Icc 1 (hi^h)).filter (fun y => y.primeFactors ⊆ P.erase p)).card := by
  classical
  let V := (Icc 1 (hi^h)).filter (fun y => y.primeFactors ⊆ P.erase p)
  let zprod := fun z : Sym W h => ((z : Multiset W).map v).prod
  have bounds (z : Sym W h) : lo^h ≤ zprod z ∧ zprod z ≤ hi^h ∧ (zprod z).primeFactors ⊆ P := by
    have hb := product_bounds hlo P ((z : Multiset W).map v) (by
      intro y hy
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
      exact hv j)
    simpa only [zprod, Multiset.card_map, Sym.card_coe] using hb
  have lands (z : Sym W h) : ordCompl[p] (zprod z) ∈ V := by
    obtain ⟨hl,hu,hs⟩ := bounds z
    have hz : zprod z ≠ 0 := (lt_of_lt_of_le (pow_pos hlo _) hl).ne'
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.ordCompl_pos p hz,(Nat.ordCompl_le _ p).trans hu⟩,?_⟩
    intro q hq
    apply mem_erase.mpr
    refine ⟨?_,hs (Nat.primeFactors_mono (Nat.ordCompl_dvd _ p) hz hq)⟩
    intro he
    subst q
    exact Nat.not_dvd_ordCompl hp hz (Nat.dvd_of_mem_primeFactors hq)
  let f : Sym W h → V := fun z => ⟨ordCompl[p] (zprod z),lands z⟩
  have fi : Function.Injective f := by
    intro z w he
    obtain ⟨zl,zu,_⟩ := bounds z
    obtain ⟨wl,wu,_⟩ := bounds w
    apply hinj
    exact same_in_window hp.one_lt hwidth zl zu wl wu (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f fi
  simpa only [Sym.card_sym_eq_choose, Fintype.card_coe, V] using hc

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H2_R1.H2 := by
  classical
  intro relations numerical n hn k hk hl hc a D ha P hP hpr anch
  let T := (Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)
  change T.card ≤ P.card
  by_contra hnot
  have hsize : P.card+1 ≤ T.card := by omega
  obtain ⟨W,hWT,hW⟩ := Finset.exists_subset_card_eq hsize
  apply hnot
  apply numerical n hn k hk hl hc a D ha P hP hpr anch
  intro p hp h hh hnarrow
  have hm (j : W) : n+a+1 ≤ n+j.val+1 ∧ n+j.val+1 ≤ n+(a+D)+1 ∧
      (n+j.val+1).primeFactors ⊆ P := by
    obtain ⟨hI,hF⟩ := mem_filter.mp (hWT j.property)
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    exact ⟨by omega,by omega,hF⟩
  have packing := project_products (fun j : W => n+j.val+1) hm (by omega)
    (hpr p hp).1 hnarrow (relations n hn k hk hl hc a D ha P hP hpr anch W hWT hW p hp h hh hnarrow)
  have heq : W.card+h-1 = h+P.card := by omega
  rwa [heq] at packing

end OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1
