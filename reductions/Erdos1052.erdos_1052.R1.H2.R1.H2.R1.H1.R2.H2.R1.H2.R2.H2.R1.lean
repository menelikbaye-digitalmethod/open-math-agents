import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2
import Mathlib

/-! A Fermat divisor forces a repeated prime of even multiplicity. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem)
set_option maxRecDepth 8192 in
theorem sixtyFour {a n:ℕ} (div:32∣a) (budget:(∀ T C : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ 1+2^a ∧
      (p%3=2 ∨ ∃ r : ℕ, r.Coprime 2 ∧ r ∣ p+1 ∧ ¬r∣n)) →
    (∀ m ∈ C, m ∣ 1+2^a ∧ m%3=2 ∧ ¬2∣m ∧ ¬5∣m) →
    (∀ m ∈ C, ∀ d ∈ C, m ≠ d → m.Coprime d) →
    (∀ m ∈ C, ∀ p ∈ T, ¬p∣m) →
    ((T.card:ℚ)+C.card+3) *
      ((∑ p ∈ T, 1/(p:ℚ))+(∑ m ∈ C, 1/(m:ℚ))) ≤ 4/2097)) : 64∣a := by
  by_contra bad
  have e : a=32*(2*(a/64)+1) := by omega
  have divides : 641∣1+2^a := by
    apply (by decide : 641∣1+2^32).trans
    rw [e,pow_mul]
    simpa only [one_pow,Nat.add_comm] using
      (show Odd (2*(a/64)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^32) 1
  have w := budget {641} ∅ (by
    intro p h; obtain rfl := Finset.mem_singleton.mp h
    exact ⟨by decide,by decide,by decide,divides,Or.inl (by decide)⟩)
    (by simp) (by simp) (by simp)
  norm_num at w

private theorem even_source {n r:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large:∀ p∈S,128≤p)
    (five:5∣n) (fr:r∈n.primeFactors) (r5:r≠5) (res:r%3=2) : Even (n.factorization r) := by
  by_contra neg
  have odd := Nat.not_even_iff_odd.mp neg
  have p5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩
  have e5 := factorization_eq_one_of_notMem hn.2 hs (by decide : Nat.Prime 5)
    (by decide) five (fun h=>by have := large _ h;omega)
  have three : 3∣1+r^n.factorization r := by
    apply (show 3∣1+r by omega).trans
    simpa only [one_pow,Nat.add_comm] using odd.nat_add_dvd_pow_add_pow r 1
  have sub : ({5,r}:Finset ℕ)⊆n.primeFactors := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact p5
    · exact fr
  have d := Finset.prod_dvd_prod_of_subset _ _ (fun p=>1+p^n.factorization p) sub
  simp only [Finset.prod_insert (show 5∉({r}:Finset ℕ) by simpa using r5.symm),
    Finset.prod_singleton,e5,pow_one] at d
  have nine : 9∣2*n := by
    rw [←prod_eq_two_mul_up hn]
    exact (Nat.mul_dvd_mul (by decide : 3∣1+5) three).trans d
  have s3 := (hs 3).mpr ⟨by decide,by decide,(show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left nine⟩
  exact (by have := large 3 s3;omega)

theorem repeated_fermat {n:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large:∀ p∈S,128≤p)
    (five:5∣n) (ordinary:∀ p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    {a t b:ℕ} (ha:a=padicValNat 2 n) (eq:a=2^t*b) (odd:Odd b) (ht:6≤t) :
    ∃ p∈S, p.Prime ∧ p%3=2 ∧ p∣Nat.fermatNumber t ∧
      2^(t+2)∣p-1 ∧ 2^(t+2)<p ∧ Even (n.factorization p) := by
  have pos : 0<padicValNat 2 n := by rw [←ha,eq];have := odd.pos;positivity
  have seed : Nat.fermatNumber t ∣ 1+2^a := by
    rw [eq,pow_mul,Nat.fermatNumber]
    simpa only [one_pow,Nat.add_comm] using odd.nat_add_dvd_pow_add_pow (2^2^t) 1
  have mod3 : Nat.fermatNumber t % 3=2 := by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    rw [e,Nat.fermatNumber,pow_succ, mul_comm (2^j),pow_mul]
    have h := (show Nat.ModEq 3 (2^2) 1 by decide).pow (2^j)
    simpa [Nat.ModEq] using h.add_right 1
  obtain ⟨p,pp,dv,res⟩ := exists_prime_mod3 _ mod3
  obtain ⟨k,pk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) pp dv
  have kn : 0<k := by by_contra! h; have := pp.two_le; simp [Nat.eq_zero_of_le_zero h] at pk;omega
  have le := Nat.le_mul_of_pos_left (2^(t+2)) kn
  have lo : 2^(t+2)<p := by omega
  have big : 256≤2^(t+2) := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤t+2 by omega)
  have v := Nat.factorization_def n Nat.prime_two
  have two : 2 ∈ n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff];omega
  have bin : 1+2^a ∣ 2*n := by
    rw [ha,←v,←prod_eq_two_mul_up hn];exact dvd_prod_of_mem _ two
  have dn := (pp.dvd_mul.mp (dv.trans (seed.trans bin))).resolve_left (fun h=>by have := Nat.le_of_dvd (by decide : 0<2) h;omega)
  have fr := Nat.mem_primeFactors.mpr ⟨pp,dn,hn.2.ne'⟩
  have mem : p∈S := by by_contra no; have := ordinary p fr (by omega) (by omega) (by omega) no;omega
  refine ⟨p,mem,pp,res,dv,⟨k,by rw [pk];simp [mul_comm]⟩,lo,even_source hn hs large five fr (by omega) res⟩
/-- At a fixed Fermat index only the odd cofactor of the binary exponent remains.
The prime witness ranges over the divisors of a single, explicit integer. -/
def H1 : Prop := ∀ t:ℕ, ∃ B:ℕ, ∀ (n:ℕ) (S:Finset ℕ) (b p:ℕ),
    (Erdos1052.IsUnitaryPerfect n) →
    (¬ Squarefree (n / 2 ^ padicValNat 2 n)) →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ p∈S,128≤p ∧ S.card+3≤p) →
    (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    (3∣n) →
    (5∣n) →
    (7∣n) →
    (19∣n) →
    (¬13∣n) →
    (∀ p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) →
    (∃ q∈n.primeFactors,q∉S ∧ n.factorization q=1 ∧ 55≤q ∧ q%42=13 ∧ 7∣1+q ∧ ∀ r∈n.primeFactors.erase q,¬7∣1+r^n.factorization r) →
    (∃ p∈n.primeFactors,p∉S ∧ n.factorization p=1 ∧ 37≤p ∧ p%114=37 ∧ 19∣1+p ∧ ∀ r∈n.primeFactors.erase p,¬19∣1+r^n.factorization r) →
    (padicValNat 2 n%16128≠8064 ∧ padicValNat 2 n%1231360≠615680) →
    (∃ z∈S,z<10^20) →
    (2101*S.card+6299<4*10^20) → 6≤t → Odd b → padicValNat 2 n=2^t*b →
    p∈S → p.Prime → p%3=2 → p∣Nat.fermatNumber t → 2^(t+2)∣p-1 →
    Even (n.factorization p) → b≤B

/-- For a fixed small repeated prime, bound only the high Fermat indices.
The second repeated prime strictly exceeds the cutoff and has even exponent. -/
def H2 : Prop := ∀ z:ℕ, ∃ K:ℕ, ∀ (n:ℕ) (S:Finset ℕ) (t b p:ℕ),
    (Erdos1052.IsUnitaryPerfect n) →
    (¬ Squarefree (n / 2 ^ padicValNat 2 n)) →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ p∈S,128≤p ∧ S.card+3≤p) →
    (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    (3∣n) →
    (5∣n) →
    (7∣n) →
    (19∣n) →
    (¬13∣n) →
    (∀ p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) →
    (∃ q∈n.primeFactors,q∉S ∧ n.factorization q=1 ∧ 55≤q ∧ q%42=13 ∧ 7∣1+q ∧ ∀ r∈n.primeFactors.erase q,¬7∣1+r^n.factorization r) →
    (∃ p∈n.primeFactors,p∉S ∧ n.factorization p=1 ∧ 37≤p ∧ p%114=37 ∧ 19∣1+p ∧ ∀ r∈n.primeFactors.erase p,¬19∣1+r^n.factorization r) →
    (padicValNat 2 n%16128≠8064 ∧ padicValNat 2 n%1231360≠615680) →
    (∃ z∈S,z<10^20) →
    (2101*S.card+6299<4*10^20) → z∈S → z<10^20 → 65≤t → Odd b → padicValNat 2 n=2^t*b →
    p∈S → p.Prime → 10^20<p → z<p → p%3=2 → p∣Nat.fermatNumber t →
    2^(t+2)∣p-1 → Even (n.factorization p) → t≤K

private theorem finite_max (f:ℕ→ℕ) (cutoff : ℕ) : ∃ m : ℕ, ∀ i : ℕ, i < cutoff → f i ≤ m :=
  ⟨(Finset.range cutoff).sup f,fun _ h=>Finset.le_sup (Finset.mem_range.mpr h)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2.H2 := by
  classical
  intro fixed high
  choose B hB using fixed
  choose K hK using high
  obtain ⟨T,hT⟩ := finite_max K (10^20)
  let M := max 64 T
  obtain ⟨A,hA⟩ := finite_max (fun t=>2^t*B t) (M+1)
  refine ⟨A,?_⟩
  intro n hn nonsq S hs size prod pos div three five seven nineteen no13 ord s7 s19 residues small card budget
  obtain ⟨t,b,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : padicValNat 2 n≠0)
  have multi := sixtyFour div budget
  rw [eq] at multi
  have ht : 6≤t := by
    by_contra! l
    obtain ⟨v,hv⟩ := odd
    interval_cases t <;> norm_num at multi <;> omega
  obtain ⟨p,mem,prime,res,dv,period,lower,even⟩ :=
    repeated_fermat hn hs (fun p m=>(size p m).1) five ord rfl eq odd ht
  have hOdd := hB t n S b p hn nonsq hs size prod three five seven nineteen no13 ord s7 s19 residues small card ht odd eq mem prime res dv period even
  have bounded : t≤M := by
    by_cases hi:65≤t
    · obtain ⟨z,sm,cut⟩ := show ∃z∈S,z<10^20 from small
      have large : 10^20<p := lt_of_lt_of_le (by decide : 10^20 < 2^67)
        ((Nat.pow_le_pow_right (by decide : 0<2) (show 67≤t+2 by omega)).trans lower.le)
      have localBound := hK z n S t b p hn nonsq hs size prod three five seven nineteen no13 ord s7 s19 residues small card sm cut hi odd eq mem prime large (by omega) res dv period even
      exact localBound.trans ((hT z cut).trans (le_max_right _ _))
    · exact le_trans (by omega : t≤64) (le_max_left _ _)
  rw [eq]
  exact (Nat.mul_le_mul_left _ hOdd).trans (hA t (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1
