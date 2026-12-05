import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @xlh1551
-- uses note #255004
-- The first step classifies a compulsory internal source from the unitary product.
-- Its signed proof and audited rational certificates are in project note 255004.
-- Source uniqueness and the unitary product identities are due to @adammcarter.
-- The inherited exponent sieve is due to @b-ionut-r. The original 13-seed
-- condition comes from the reduction of @PianothShaveck.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem periodic {b q T : ℕ} (unit : b^T ≡ 1 [MOD q]) (m : ℕ) :
    q∣b^m+1 ↔ q∣b^(m%T)+1 := by
  have power : b^m ≡ b^(m%T) [MOD q] := calc
    b^m = b^(m%T)*(b^T)^(m/T) := by conv_lhs => rw [←Nat.mod_add_div m T,pow_add,pow_mul]
    _ ≡ b^(m%T)*1^(m/T) [MOD q] := (Nat.ModEq.refl _).mul (unit.pow _)
    _ = _ := by simp
  have add := power.add (Nat.ModEq.refl 1)
  exact ⟨fun hd => Nat.modEq_zero_iff_dvd.mp (add.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)),
    fun hd => Nat.modEq_zero_iff_dvd.mp (add.trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

private theorem no_even_seed (q b T m : ℕ) (nz : 0<T) (evT : 2∣T)
    (unit : b^T ≡ 1 [MOD q]) (table : ∀ i : Fin T, 2∣i.val → ¬q∣b^i.val+1)
    (ev : 2∣m) : ¬q∣b^m+1 := by
  intro hd
  have md : 2∣m%T := (Nat.dvd_mod_iff evT).mpr ev
  exact table ⟨m%T,Nat.mod_lt _ nz⟩ md ((periodic unit m).mp hd)

private theorem five_no_quinary {p e : ℕ} (pin : p∈({11,23,29,47,59}:Finset ℕ))
    (ev : 2∣e) : ¬p∣5^e+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin
  rcases pin with rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact no_even_seed _ 5 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 46 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 58 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev

private theorem pair29 {m : ℕ} (hd : 29∣2^m+1) : 113∣2^m+1 := by
  have eq := (periodic (by decide +kernel : 2^28 ≡ 1 [MOD 29]) m).mp hd
  have table : ∀ i : Fin 28, 29∣2^i.val+1 → 113∣2^i.val+1 := by decide +kernel
  exact (periodic (by decide +kernel : 2^28 ≡ 1 [MOD 113]) m).mpr (table ⟨m%28,Nat.mod_lt _ (by decide)⟩ eq)

private theorem five_no_binary {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ev : 2∣padicValNat 2 n)
    (pin : p∈({11,23,29,47,59}:Finset ℕ)) (pm : p∈({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ)) :
    ¬p∣2^(padicValNat 2 n)+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin
  rcases pin with rfl|rfl|rfl|rfl|rfl
  · exact no_even_seed 11 2 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
  · exact no_even_seed 23 2 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
  · intro hd
    obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨_,s2,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
    have other := s2 113 (by decide) (by decide) (by decide) (pair29 hd)
    have := s3 3 (by decide) (by decide) (by decide) 29 pm 113 other (by decide) (by decide)
    omega
  · exact no_even_seed 47 2 46 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
  · exact no_even_seed 59 2 58 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev

private theorem one_mod_four {q b e : ℕ} (qp : q.Prime) (q2 : q≠2) (ev : 2∣e)
    (dv : q∣b^e+1) : q%4=1 := by
  obtain ⟨t,rfl⟩ := ev
  have dv' : q∣(b^t)^(2^1)+1 := by rwa [Nat.mul_comm 2 t,pow_mul] at dv
  obtain ⟨u,eu⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 dv'
  change q=u*4+1 at eu
  omega

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) →
    16≤padicValNat 2 n → 16≤n.factorization 5 → n.factorization 5%4=2 →
    ∃ p∈({11,23,29,47,59}:Finset ℕ), p∣n

-- The 207 inherited exclusions follow from the parent theorem w9_sieve and setup.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 →
    13 ∣ n →
    7 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    n.factorization 5 % 668 ≠ 334 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    (∀ q : ℕ, q.Prime → q≠2 → q≠5 →
      (q∣2^(padicValNat 2 n)+1 ∨ q∣5^n.factorization 5+1) → q%12=1) →
    (∃ p∈({11,23,29,47,59}:Finset ℕ), p∣n ∧
      (¬p∣2^(padicValNat 2 n)+1) ∧ (¬p∣5^n.factorization 5+1) ∧
      (∃ y∈({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ), p∣y+1 ∧ y%3=1) ∧
      (∀ y∈({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ), 3∣y+1 → y=p)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro classify remaining
  obtain ⟨A,bound⟩ := remaining
  refine ⟨max A 15,?_⟩
  intro n h hs he ee es odddiv m14 rs qseed res d13 d7 m12 extra ex334
  by_cases big : 16≤padicValNat 2 n
  · obtain ⟨p,pin,pd⟩ := classify n h hs big (by omega) res
    have props : ∀ z∈({11,23,29,47,59}:Finset ℕ), z.Prime ∧ z≠2 ∧ z≠5 ∧ 3∣z+1 ∧ 7≤z := by
      intro z mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨pp,p2,p5,pe,pl⟩ := props p pin
    let S := ({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ)
    have pm : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,
      Nat.mem_primeFactors.mpr ⟨pp,pd,h.2.ne'⟩⟩,by simpa using p5⟩
    obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨_,s2,s3,s4,_,_,s7,_⟩ := facts hP (hK5 _) E
    have only (y : ℕ) (ym : y∈S) (ye : 3∣y+1) : y=p :=
      s3 3 (by decide) (by decide) (by decide) y ym p pm ye pe
    have ev : 2∣padicValNat 2 n := by
      by_contra miss
      have od := Nat.odd_iff.mpr (show padicValNat 2 n%2=1 by omega)
      have d : 3∣2^(padicValNat 2 n)+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 2 1
      exact s4 3 (by decide) (by decide) (by decide) d p pm pe
    have nb := five_no_binary h hs ev pin pm
    have nf := five_no_quinary pin (by omega : 2∣n.factorization 5)
    have primeClass (q : ℕ) (qp : q.Prime) (q2 : q≠2) (q5 : q≠5)
        (seed : q∣2^(padicValNat 2 n)+1 ∨ q∣5^n.factorization 5+1) : q%12=1 := by
      have qm : q∈S := seed.elim (s2 q qp q2 (by simpa using q5)) (fun dv =>
        s7 q qp q2 (by simpa using q5) (by simpa only [Nat.add_comm 1] using dv))
      have four : q%4=1 := seed.elim (one_mod_four qp q2 ev) (one_mod_four qp q2 (by omega : 2∣n.factorization 5))
      have nz : ¬3∣q := by intro d;have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d;omega
      have nedge : ¬3∣q+1 := by intro edge;have eq := only q qm edge;subst q;exact seed.elim nb nf
      have three : q%3=1 := by omega
      have check : ∀ i : Fin 12, i.val%4=1 → i.val%3=1 → i.val=1 := by decide
      exact check ⟨q%12,Nat.mod_lt _ (by decide)⟩ (by simpa only [Nat.mod_mod_of_dvd q (by decide : 4∣12)] using four)
        (by simpa only [Nat.mod_mod_of_dvd q (by decide : 3∣12)] using three)
    have mres : padicValNat 2 n%4=2 := by
      by_contra miss
      obtain ⟨k,ek⟩ : 4∣padicValNat 2 n := by omega
      have b3 : (2^(padicValNat 2 n)+1)%3=2 := by
        rw [ek,pow_mul];have me := ((by decide : 2^4 ≡ 1 [MOD 3]).pow k).add (Nat.ModEq.refl 1)
        simpa [Nat.ModEq] using me
      obtain ⟨q,qp,qd,qr⟩ := exists_prime_mod3 _ b3
      have n2 : q≠2 := by rintro rfl;have := dvd_pow_self 2 (by omega : padicValNat 2 n≠0);omega
      have n5 : q≠5 := by
        rintro rfl
        have rem : (2^(padicValNat 2 n)+1)%5=2 := by
          rw [ek,pow_mul];have me := ((by decide : 2^4 ≡ 1 [MOD 5]).pow k).add (Nat.ModEq.refl 1)
          simpa [Nat.ModEq] using me
        omega
      have qr12 := primeClass q qp n2 n5 (Or.inl qd)
      have qr3 : q%3=1 := by
        rw [←Nat.mod_mod_of_dvd q (by decide : 3∣12),qr12]
      omega
    have parent : ∃ y∈S, p∣y+1 ∧ y%3=1 := by
      have div := (Finset.dvd_prod_of_mem (fun a : ℕ => a) pm).mul_left (2^(padicValNat 2 n+1)*5^n.factorization 5)
      dsimp only [S] at div
      rw [← E] at div
      rcases pp.dvd_mul.mp div with seed|last
      · rcases pp.dvd_mul.mp seed with b|f
        · exact (nb b).elim
        · exact (nf (by simpa only [Nat.add_comm 1] using f)).elim
      · obtain ⟨y,ym,yd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp last
        refine ⟨y,ym,yd,?_⟩
        have yp := hP y ym
        have twice := two_mul_le pp p2 yp.1 yp.2 yd
        have nz : ¬3∣y := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three yp.1).mp d;omega
        have ned : ¬3∣y+1 := fun d => by have := only y ym d;omega
        omega
    exact (bound n h hs he ee es odddiv m14 rs qseed res d13 d7 m12 ex334 big mres primeClass
      ⟨p,pin,pd,nb,nf,parent,only⟩).trans (le_max_left _ _)
  · exact (show padicValNat 2 n≤15 by omega).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
