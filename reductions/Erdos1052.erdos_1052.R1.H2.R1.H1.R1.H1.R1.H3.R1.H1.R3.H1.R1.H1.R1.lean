import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H1.R1.H1
-- Credit: @attaboy11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1 (terminal_shape)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3
  (even_seed_prime_shift_two even_seed_smooth_terminal smooth_seed_exact_cost neg_three_nonsquare)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

/- A prime in the original terminal set has p+1 supported on 2 and 3.
Split on whether the 3 exponent is zero. In either case its unique
factor in the unitary product must come from a seed or from q+1.
For a ternary terminal only even ternary seeds are possible. Its
ordinary supplier cannot have shift 2p, or any multiplier 2 mod 6. -/

def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
    let T := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
    let e := n.factorization 3
    let R := T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧ p ∣ 3^e+1))
    let a := n.factorization 2
    let X := R.filter (fun p => ¬p ∣ 2^a+1 ∧ ¬(e.factorization 2 = 2 ∧ p ∣ 3^e+1))
    (X.filter (fun p => p+1 = 2^(p+1).factorization 2 ∧
      ((Odd e ∧ p ∣ 3^e+1) ∨ ∃ q ∈ P, p ∣ q+1))).card ≤ L

open scoped Classical in
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
    let T := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
    let e := n.factorization 3
    let R := T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧ p ∣ 3^e+1))
    let a := n.factorization 2
    let X := R.filter (fun p => ¬p ∣ 2^a+1 ∧ ¬(e.factorization 2 = 2 ∧ p ∣ 3^e+1))
    (X.filter (fun p => p%3 = 2 ∧
      ((Even e ∧ p ∣ 3^e+1 ∧ p+1=2*3^(p+1).factorization 3 ∧
        padicValNat 2 e = padicValNat 2 (3^((p+1).factorization 3)-1)) ∨
       ∃ q ∈ P, ∃ k : ℕ, q+1=k*p ∧ 4 ≤ k ∧ (k%6=0 ∨ k%6=4)))).card ≤ L

/-- If the supplied odd prime is -1 modulo 3, then an ordinary prime supplier
has even multiplier 0 or 4 modulo 6. In particular a doubling edge is impossible. -/
theorem multiplier {p q k : Nat} (podd : p%2=1) (p3 : p%3=2) (qodd : q%2=1)
    (q3 : q%3 ≠ 0) (edge : q+1=k*p) : 4 ≤ k ∧ (k%6=0 ∨ k%6=4) := by
  have two : (q+1)%2 = (k%2 * (p%2))%2 := by rw [edge, Nat.mul_mod]
  rw [podd, Nat.mul_one, Nat.mod_mod] at two
  have three : (q+1)%3 = (k%3 * (p%3))%3 := by rw [edge, Nat.mul_mod]
  rw [p3] at three
  have notTwo : k%3 ≠ 2 := by
    intro bad
    rw [bad] at three
    omega
  have nz : k ≠ 0 := by rintro rfl; simp at edge
  omega


theorem terminal_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : 500 < n.factorization 3) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
    ∀ p ∈ P, ¬ p ∣ 2^n.factorization 2+1 →
      p ∣ 3^n.factorization 3+1 ∨ ∃ q ∈ P, p ∣ q+1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2 ≤ n.factorization r := fun h =>
      h3 ((kernel r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3pf := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  change ∀ p ∈ P, _ 
  intro p hp hbin
  have pr := (hP p hp).1
  have hd : p ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  have bal : p ∣ (2^n.factorization 2+1)*(1+3^n.factorization 3)*∏ q ∈ P, (q+1) := by
    rw [E]
    exact hd.mul_left (2^(n.factorization 2+1)*3^n.factorization 3)
  rcases pr.dvd_mul.mp bal with left | right
  · rcases pr.dvd_mul.mp left with bin | ter
    · exact (hbin bin).elim
    · exact Or.inl (by simpa [Nat.add_comm] using ter)
  · exact Or.inr (pr.prime.exists_mem_finset_dvd right)

theorem ternary_exponent_even {p e : ℕ} (pr : p.Prime) (hp : 3 < p)
    (hmod : p % 3 = 2) (hseed : p ∣ 3^e+1) : Even e := by
  letI : Fact p.Prime := ⟨pr⟩
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  push_cast at hz
  have neg : (3 : ZMod p)^e = -1 := eq_neg_of_add_eq_zero_left hz
  apply neg_three_nonsquare p hp hmod
  refine ⟨(3 : ZMod p)^(k+1), ?_⟩
  rw [←pow_add, show k+1+(k+1) = e+1 by omega, pow_succ, neg]
  ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A+B,?_⟩
  intro n hn kernel he
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
  let T := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
  let e := n.factorization 3
  let R := T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧ p ∣ 3^e+1))
  let a := n.factorization 2
  let X := R.filter (fun p => ¬p ∣ 2^a+1 ∧ ¬(e.factorization 2 = 2 ∧ p ∣ 3^e+1))
  change X.card ≤ A+B
  let pure := fun p : ℕ => (p+1).factorization 3 = 0
  have left : (X.filter pure).card ≤ A := by
    apply (Finset.card_le_card ?_).trans (hA n hn kernel he)
    intro p hmem
    obtain ⟨hx,hzero⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr,nb,_⟩ := Finset.mem_filter.mp hx
    have ht : p ∈ T := (Finset.mem_filter.mp hr).1
    have hp : p ∈ P := (Finset.mem_filter.mp ht).1
    obtain ⟨pr,gt,form⟩ := terminal_shape hn kernel he p ht
    change (p+1).factorization 3 = 0 at hzero
    apply Finset.mem_filter.mpr
    refine ⟨hx,by simpa [hzero] using form,?_⟩
    rcases terminal_source hn kernel he p hp nb with seed | ordinary
    · apply Or.inl
      refine ⟨Nat.not_even_iff_odd.mp ?_,seed⟩
      intro ev
      have f := even_seed_smooth_terminal pr gt ev seed form
      rw [hzero] at f
      simp at f
      omega
    · exact Or.inr ordinary
  have right : (X.filter (fun p => ¬ pure p)).card ≤ B := by
    apply (Finset.card_le_card ?_).trans (hB n hn kernel he)
    intro p hmem
    obtain ⟨hx,hnz⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr,nb,_⟩ := Finset.mem_filter.mp hx
    have ht : p ∈ T := (Finset.mem_filter.mp hr).1
    have hp : p ∈ P := (Finset.mem_filter.mp ht).1
    obtain ⟨pr,gt,form⟩ := terminal_shape hn kernel he p ht
    change (p+1).factorization 3 ≠ 0 at hnz
    have div : 3 ∣ p+1 := form ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hnz) _
    have p3 : p%3=2 := by omega
    refine Finset.mem_filter.mpr ⟨hx,p3,?_⟩
    rcases terminal_source hn kernel he p hp nb with seed | ⟨q,hq,d⟩
    · have ev := ternary_exponent_even pr gt p3 seed
      have sh := even_seed_smooth_terminal pr gt ev seed form
      letI : Fact p.Prime := ⟨pr⟩
      exact Or.inl ⟨ev,seed,sh,smooth_seed_exact_cost p ((p+1).factorization 3) e gt (Nat.pos_of_ne_zero hnz) sh ev
        (show 0 < e by dsimp [e]; omega) seed⟩
    · obtain ⟨k,edge⟩ := d
      have edge' : q+1=k*p := edge.trans (Nat.mul_comm p k)
      have hqE := (Finset.mem_filter.mp hq).1
      have qp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqE)
      have q2 := Finset.ne_of_mem_erase hqE
      have q3 : q ≠ 3 := fun h => (Finset.mem_filter.mp hq).2 (Finset.mem_singleton.mpr h)
      have qres : q%3 ≠ 0 := fun h =>
        q3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
      have gap := multiplier (Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)))
        p3 (Nat.odd_iff.mp (qp.odd_of_ne_two q2)) qres edge'
      exact Or.inr ⟨q,hq,k,edge',gap⟩
  have split := Finset.card_filter_add_card_filter_not (s:=X) pure
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R1
