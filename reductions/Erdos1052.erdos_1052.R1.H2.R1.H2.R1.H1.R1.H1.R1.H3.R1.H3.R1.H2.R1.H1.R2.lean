import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Small prime factors of the cyclotomic source and the quadratic companion.
All odd prime divisors below the least repeated prime have exponent one.
Their successors, the companion successor, and the contribution from z must
therefore share a single copy of every such prime. The finite problem refers
only to subsets of the primes below z. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R2

open Finset

def H1 : Prop :=
  ∀ z t : ℕ, ∀ D : Finset ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    t ∈ ([15,45,63,75,99,105] : List ℕ) →
    let P := (z^2+1)/2
    let m := (z-1)/2
    let W := m^2+m+1
    P.Prime →
    (∀ q : ℕ, q.Prime → q ∣ W → q % 3 = 1) →
    (∀ q : ℕ, q.Prime → q < 1899 → q ∣ W →
      (q=19 ∨ q=991 ∨ q=1783) ∧ ¬ q^2 ∣ W) →
    (∀ q ∈ D, q.Prime ∧ q ≠ 2 ∧ q < z ∧ (q < 1899 → q ∈ ([2,3,5,7,19,31,223,991,1783] : List ℕ))) →
    (∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∈ D) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < z →
      let T := (P+1) * (z^(2*t)+1) * (∏ r ∈ D, (r+1))
      (q ∣ T → q ∈ D) ∧ ¬ q^2 ∣ T) →
    t ≠ 45 ∧ t ≠ 105 ∧ (t = 63 → z = 17989) ∧ (t = 99 → z = 48481) ∧
    (t = 75 → z ∈ ([2731,190369] : List ℕ)) ∧
    (t = 15 → z ∈ ([2731,21589,32941,60161,163981,190369] : List ℕ))

def H2 : Prop := ∀ z : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → 2≤S.card → n.factorization P=1 → ¬P∣u →
    (∀r∈n.primeFactors,r≠z → ¬P∣r^n.factorization r+1) →
    let m:=(z-1)/2
    let W:=m^2+m+1
    W∣n → (∀q : ℕ,q.Prime → q∣W → q%3=1) →
    (∀q : ℕ,q.Prime → q<1899 → q∣W → (q=19 ∨ q=991 ∨ q=1783) ∧ ¬q^2∣W) →
    (S.card=2 → ∃r∈S,z<r ∧ r∣2^a+1 ∧ r%3=2 ∧ 256∣r-1 ∧ Even (n.factorization r)) →
    (∀ t : ℕ, t ∈ ([15,45,63,75,99,105] : List ℕ) → t ∣ u → t ≠ 45 ∧ t ≠ 105 ∧ (t = 63 → z = 17989) ∧ (t = 99 → z = 48481) ∧
    (t = 75 → z ∈ ([2731,190369] : List ℕ)) ∧
    (t = 15 → z ∈ ([2731,21589,32941,60161,163981,190369] : List ℕ))) → a≤A

theorem factor_once {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have hlow := (hp.dvd_iff_one_le_factorization hn).mp hd
  have hhigh : ¬ 2 ≤ n.factorization p := fun hh => hs ((hp.pow_dvd_iff_le_factorization hn).mpr hh)
  omega

theorem projected_product {n z P u t : ℕ} {D : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors) (hP : P ∈ n.primeFactors)
    (hd : D ⊆ n.primeFactors) (hzD : z ∉ D) (hPD : P ∉ D) (hPz : P ≠ z)
    (simple : ∀ q ∈ D, n.factorization q = 1) (hPone : n.factorization P = 1)
    (hzu : n.factorization z = 2 * u) (hu : Odd u) (ht : t ∣ u) :
    (P + 1) * (z^(2*t) + 1) * (∏ q ∈ D, (q+1)) ∣ 2*n := by
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  have hfull : (∏ p ∈ n.primeFactors, f p) = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hcomb : insert P (insert z D) ⊆ n.primeFactors :=
    Finset.insert_subset hP (Finset.insert_subset hz hd)
  have hsub := Finset.prod_dvd_prod_of_subset (insert P (insert z D)) n.primeFactors f hcomb
  have hPn : P ∉ insert z D := by simp [hPz, hPD]
  have hrest : (∏ q ∈ D, f q) = ∏ q ∈ D, (q+1) := by
    apply Finset.prod_congr rfl
    intro q hq
    simp [f, simple q hq, Nat.add_comm]
  rw [Finset.prod_insert hPn, Finset.prod_insert hzD, hrest, hfull] at hsub
  have hfp : f P = P+1 := by simp [f, hPone, Nat.add_comm]
  have hfz : f z = z^(2*u)+1 := by simp [f, hzu, Nat.add_comm]
  rw [hfp, hfz, ← Nat.mul_assoc] at hsub
  apply dvd_trans _ hsub
  apply mul_dvd_mul _ (dvd_refl _)
  apply mul_dvd_mul (dvd_refl _) _
  obtain ⟨k, hk⟩ := ht
  have htk : Odd (t*k) := by simpa only [← hk] using hu
  have hok : Odd k := (Nat.odd_mul.mp htk).2
  have harr := hok.nat_add_dvd_pow_add_pow (z^(2*t)) 1
  simpa only [one_pow, ← pow_mul, Nat.mul_assoc, ← hk] using harr

theorem list_primes (q : ℕ) (hq : q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ)) :
    q.Prime ∧ q ≠ 2 ∧ q < 2622 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro finite residual z
  obtain ⟨A, bound⟩ := residual z
  refine ⟨A, ?_⟩
  intro n S
  dsimp only
  intro hz lo hi hn support hzS least card psize rup rlow ha enlarge small knownp u hu he
    hP hPn hc hPone hPu onlyP hW wmod wsmall binary
  apply bound n S hz lo hi hn support hzS least card psize rup rlow ha enlarge small knownp
    u hu he hP hPn hc hPone hPu onlyP hW wmod wsmall binary
  let P := (z^2+1)/2
  let D := n.primeFactors.filter fun q => q ≠ 2 ∧ q < z
  have Pgt : z < P := by
    have hl := Nat.mul_le_mul_right z (show 3 ≤ z by omega)
    dsimp [P]
    rw [pow_two]
    omega
  have sub : D ⊆ n.primeFactors := Finset.filter_subset _ _
  have info (q : ℕ) (hq : q ∈ D) : q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q < z := by
    obtain ⟨hm,ha'⟩ := Finset.mem_filter.mp hq
    exact ⟨(Nat.mem_primeFactors.mp hm).1,(Nat.mem_primeFactors.mp hm).2.1,ha'⟩
  have sqfree (q : ℕ) (pp : q.Prime) (h2 : q ≠ 2) (hlt : q < z) : ¬ q^2 ∣ n := by
    intro hdvd
    exact (Nat.not_le_of_gt hlt) (least q ((support q).mpr ⟨pp,h2,hdvd⟩))
  have single (q : ℕ) (hq : q ∈ D) : n.factorization q = 1 := by
    obtain ⟨pp,dvdn,h2,hlt⟩ := info q hq
    exact factor_once hn.2.ne' pp dvdn (sqfree q pp h2 hlt)
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((support z).mp hzS).2.2, hn.2.ne'⟩
  have hPmem : P ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hP,hPn,hn.2.ne'⟩
  have hzD : z ∉ D := fun hh => (Nat.lt_irrefl z) (info z hh).2.2.2
  have hPD : P ∉ D := fun hh => (Nat.not_lt_of_ge Pgt.le) (info P hh).2.2.2
  intro t ht hd
  apply finite z t D hz lo hi ht hP wmod wsmall
  · intro q hq
    obtain ⟨pp,qd,h2,hlt⟩ := info q hq
    exact ⟨pp,h2,hlt,small q pp qd⟩
  · intro q hq
    obtain ⟨pp,h2,hlt⟩ := list_primes q hq
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,knownp q hq,hn.2.ne'⟩,
      h2,hlt.trans_le lo⟩
  · have prod := projected_product hn hzmem hPmem sub hzD hPD Pgt.ne' single hPone he hu hd
    intro q pp h2 hlt
    have cop := (Nat.coprime_primes pp Nat.prime_two).mpr h2
    constructor
    · intro hq
      have divn := cop.dvd_of_dvd_mul_left (hq.trans prod)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,divn,hn.2.ne'⟩,h2,hlt⟩
    · intro hsq
      exact sqfree q pp h2 hlt ((cop.pow_left 2).dvd_of_dvd_mul_left (hsq.trans prod))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R2
