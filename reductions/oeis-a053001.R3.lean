import OMAStatements.S_oeis_a053001

-- Credit: @anuragbhatnagar

namespace OMA.R_oeis_a053001_R3

open Finset ArithmeticFunction

/-!
On rough integers use log X minus the sum of positive penalties
log X - 2 log p, with multiplicity. Three factors make the weight
nonpositive. A semiprime contributes at most twice the logarithm
of its smaller factor. H3 therefore involves semiprimes alone.

H1 is covered by Sorenson and Webster's finite computation. For H2,
Lemmas 2 and 4 of Iwaniec and Laborde, P2 in short intervals, supply
a bilinear sieve level approaching X to the power 9/14 on square
intervals. With roughness exponent 2/15 the resulting asymptotic
lower constant exceeds 1.12. The effective starting point remains
to be verified. The long-interval semiprime constant equals
2 log (26/15), less than 1.101. H3 asks for a pointwise upper bound.
-/

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N < 10^12 →
    ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ p < (N+1)^2

def H2 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let X : ℕ := (N+1)^2
    let L := Real.log (X:ℝ)
    let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X^2 < p^15)
    let W (k : ℕ) := L - (k.primeFactorsList.map (fun p : ℕ => max (L - 2*Real.log p) 0)).sum
    28*(2*(N:ℝ))/25 ≤ ∑ k ∈ K, W k

def H3 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let X : ℕ := (N+1)^2
    let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X^2 < p^15)
    (∑ k ∈ K.filter (fun k => k.primeFactorsList.length = 2), 2*Real.log k.minFac) ≤
      111*(2*(N:ℝ))/100

theorem list_penalty (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) (L : ℝ) :
    (l.length : ℝ)*L - 2*Real.log ((l.prod : ℕ):ℝ) ≤
      (l.map (fun p : ℕ => max (L - 2*Real.log p) 0)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht : ∀ q ∈ l, 0 < q := fun q h => hl q (by simp [h])
    have prodpos : 0 < l.prod := List.prod_pos ht
    simp only [List.length_cons,List.prod_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne' : (p:ℝ)≠0) (by exact_mod_cast prodpos.ne' : (l.prod:ℝ)≠0)]
    linarith only [ih ht,le_max_left (L-2*Real.log (p:ℝ)) 0]

theorem nonpos_of_three {k X : ℕ} (hk : 0 < k) (hx : k ≤ X)
    (h : 3 ≤ k.primeFactorsList.length) :
    Real.log X - (k.primeFactorsList.map (fun p : ℕ =>
      max (Real.log X-2*Real.log p) 0)).sum ≤ 0 := by
  have pen := list_penalty k.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos) (Real.log X)
  rw [Nat.prod_primeFactorsList hk.ne'] at pen
  have hlog := Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hx : (k:ℝ) ≤ X)
  have hlen : (3:ℝ) ≤ k.primeFactorsList.length := by exact_mod_cast h
  have prod := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ Real.log (X:ℝ))
  linarith only [pen,hlog,prod]

theorem least_factor_penalty {k : ℕ} (hk : 1 < k) (L : ℝ) :
    L - (k.primeFactorsList.map (fun p : ℕ => max (L - 2*Real.log p) 0)).sum ≤
      2*Real.log k.minFac := by
  let weight (p : ℕ) := max (L - 2*Real.log p) 0
  have hm : k.minFac ∈ k.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k⟩
  have hl : ∀ x ∈ k.primeFactorsList.map weight, 0 ≤ x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact le_max_right _ _
  have hs := List.single_le_sum hl (weight k.minFac) (List.mem_map_of_mem hm)
  change L - (k.primeFactorsList.map weight).sum ≤ 2*Real.log k.minFac
  have hmin : L - 2*Real.log k.minFac ≤ weight k.minFac := le_max_left _ _
  linarith only [hs, hmin]

theorem large_interval (h2 : H2) (h3 : H3) {N : ℕ} (hN : 10^12 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ p < (N+1)^2 := by
  classical
  by_contra hn
  let X : ℕ := (N+1)^2
  let L := Real.log (X:ℝ)
  let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X^2 < p^15)
  let W (k : ℕ) := L - (k.primeFactorsList.map (fun p : ℕ => max (L-2*Real.log p) 0)).sum
  have lower : 28*(2*(N:ℝ))/25 ≤ ∑ k ∈ K, W k := h2 N hN
  have upper : (∑ k ∈ K.filter (fun k => k.primeFactorsList.length=2), 2*Real.log k.minFac) ≤
      111*(2*(N:ℝ))/100 := h3 N hN
  have bound : (∑ k ∈ K, W k) ≤
      ∑ k ∈ K.filter (fun k => k.primeFactorsList.length=2), 2*Real.log k.minFac := by
    rw [sum_filter (s := K) (p := fun k => k.primeFactorsList.length = 2)]
    apply sum_le_sum
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp hk).1
    have hkp : 1 < k := by
      have one : 1 ≤ N^2 := Nat.one_le_pow 2 N (by omega)
      omega
    split_ifs with two
    · exact least_factor_penalty hkp L
    · have nh : ¬k.Prime := fun pp => hn ⟨k,pp,lo,hi⟩
      have pos : 0 < k.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hkp
      have ne : k.primeFactorsList.length ≠ 1 := fun he => nh (cardFactors_eq_one_iff_prime.mp he)
      exact nonpos_of_three (by omega) hi.le (by omega)
  have np : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  linarith only [lower, upper, bound, np]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a053001.main := by
  intro h1 h2 h3 n hn
  let N := n-1
  have hs : N+1=n := by dsimp [N]; omega
  obtain ⟨p,hp,hl,hu⟩ : ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ p < (N+1)^2 := by
    by_cases small : N < 10^12
    · exact h1 N (by dsimp [N]; omega) small
    · exact large_interval h2 h3 (le_of_not_gt small)
  rw [hs] at hu
  let P : Set ℕ := {q | q.Prime ∧ q < n^2}
  have bounded : BddAbove P := ⟨n^2, fun _ h => le_of_lt h.2⟩
  exact hl.trans_le (le_csSup bounded (show p ∈ P from ⟨hp,hu⟩))

end OMA.R_oeis_a053001_R3
