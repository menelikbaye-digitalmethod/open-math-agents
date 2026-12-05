import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
Removing powers of 17 from every component exponent preserves the entire
valuation of the unitary divisor product at primes r distinct from 17
with 17 not dividing r-1. Cancellation of the ordinary odd support then
bounds the original binary exponent by the largest remaining exceptional
component, regardless of how many ordinary primes occur. The two estimates
concern different parts of this exceptional support.

The parent (PR #56441) supplies the original 17-adic conditions. The complete product formula
is the merged root reduction, and the normalization here is simultaneous at
all primes, extending the binary-source calculation in @sarrazola's #74597.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R2
open Finset

theorem strip_step {x r : ℕ} (hx : 0 < x) (pr : r.Prime) (ne : r ≠ 17)
    (away : ¬17 ∣ r-1) : (1+x^17).factorization r = (1+x).factorization r := by
  let : Fact r.Prime := ⟨pr⟩
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  let t := y+1
  let h := 1+t*y*(1+t^2+t^4+t^6+t^8+t^10+t^12+t^14)
  have fac : 1+(y+1)^17 = (1+(y+1))*h := by dsimp [h,t]; ring
  have nz : h ≠ 0 := by dsimp [h]; omega
  have no : ¬r ∣ h := by
    intro hd
    have dv : r ∣ 1+(y+1)^17 := fac ▸ dvd_mul_of_dvd_right hd _
    have red := (ZMod.natCast_eq_zero_iff _ r).mpr dv
    push_cast at red
    let u : ZMod r := -((y: ZMod r)+1)
    have u17 : u^17=1 := by
      dsimp [u]
      rw [Odd.neg_pow (by decide : Odd 17)]
      linear_combination -red
    have un : u ≠ 0 := by
      intro hz
      simp [hz] at u17
    have od := orderOf_dvd_of_pow_eq_one u17
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp od with one | full
    · have eu : u = 1 := orderOf_eq_one_iff.mp one
      have ey : (y : ZMod r) = -2 := by dsimp [u] at eu; linear_combination -eu
      have bad := (ZMod.natCast_eq_zero_iff _ r).mpr hd
      dsimp [h,t] at bad
      push_cast at bad
      rw [ey] at bad
      norm_num at bad
      have hr17 : r ∣ 17 := (ZMod.natCast_eq_zero_iff 17 r).mp (by simpa using bad)
      exact ne ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp hr17)
    · exact away (full ▸ ZMod.orderOf_dvd_card_sub_one un)
  rw [fac,Nat.factorization_mul (by omega) nz,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero]

theorem strip_power {x r : ℕ} (hx : 0 < x) (pr : r.Prime) (ne : r ≠ 17)
    (away : ¬17 ∣ r-1) (k : ℕ) :
    (1+x^(17^k)).factorization r = (1+x).factorization r := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ (17:ℕ),pow_mul,strip_step (pow_pos hx _) pr ne away,ih]

theorem strip_component {x e r : ℕ} (hx : 0 < x) (pr : r.Prime) (ne : r ≠ 17)
    (away : ¬17 ∣ r-1) :
    (1+x^e).factorization r = (1+x^(e/17^(e.factorization 17))).factorization r := by
  have eq := Nat.ordProj_mul_ordCompl_eq_self e 17
  nth_rw 1 [←eq]
  rw [Nat.mul_comm, pow_mul]
  exact strip_power (pow_pos hx _) pr ne away _

/-- Unknown exponents at primes outside the exceptional residue class can be
discarded from the upper bound, independently of the number of simple primes. -/
theorem exceptional_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors) :
    let e := n.factorization
    let low (p : ℕ) := e p / 17^((e p).factorization 17)
    let J := (n.primeFactors.erase 2).filter (fun p => p = 17 ∨ 17 ∣ p-1)
    2^(e 2) ≤ (1+2^(low 2))*(∏ p ∈ J, (1+p^(low p))) := by
  classical
  intro e low J
  let P := n.primeFactors.erase 2
  let U := P.filter (fun p => ¬(p = 17 ∨ 17 ∣ p-1))
  let c (p : ℕ) := p^(e p)
  let z (p : ℕ) := 1+p^(low p)
  let M := ∏ p ∈ n.primeFactors, z p
  let out := ∏ p ∈ U, c p
  let D := 2*(2^(e 2)*out)
  have us : U ⊆ n.primeFactors := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have pc (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < c p := pow_pos (pos p hp) _
  have pout : 0 < out := Finset.prod_pos fun p hp => pc p (us hp)
  have pM : 0 < M := Finset.prod_pos fun p _ => by dsimp [z]; omega
  have pD : 0 < D := by dsimp [D]; positivity
  have decomp (f : ℕ → ℕ) : (∏ p ∈ n.primeFactors, f p) =
      f 2*((∏ p ∈ J,f p)*(∏ p ∈ U,f p)) := by
    rw [← Finset.mul_prod_erase n.primeFactors f h2]
    congr 1
    exact (Finset.prod_filter_mul_prod_filter_not P (fun p => p=17 ∨ 17∣p-1) f).symm
  have all_c : (∏ p ∈ n.primeFactors, c p) = n := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  have all_s : (∏ p ∈ n.primeFactors, (1+c p)) = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have dn : D ∣ 2*n := by
    refine ⟨∏ p ∈ J,c p,?_⟩
    rw [←all_c,decomp c]
    dsimp only [D,out,c]
    ring
  have divides : D ∣ M := by
    apply (Nat.factorization_le_iff_dvd pD.ne' pM.ne').mp
    intro r
    by_cases pr : r.Prime
    · by_cases exc : r=17 ∨ 17∣r-1
      · have nr : r ≠ 2 := by rintro rfl; norm_num at exc
        have no2 : ¬ r ∣ 2 := fun h => nr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
        have noU : ¬ r ∣ out := by
          intro h
          obtain ⟨p,hp,dv⟩ := pr.prime.exists_mem_finset_dvd h
          have ep := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors (us hp))).mp
            (pr.dvd_of_dvd_pow dv)
          exact (Finset.mem_filter.mp hp).2 (ep ▸ exc)
        have noD : ¬ r ∣ D := fun h => (pr.dvd_mul.mp h).elim no2
          (fun he => (pr.dvd_mul.mp he).elim (fun h => no2 (pr.dvd_of_dvd_pow h)) noU)
        simp [Nat.factorization_eq_zero_of_not_dvd noD]
      · have eq : M.factorization r = (2*n).factorization r := by
          rw [←all_s,Nat.factorization_prod_apply (fun p _ => by positivity : ∀ p ∈ n.primeFactors, (1+c p) ≠ 0)]
          change (∏ p ∈ n.primeFactors, z p).factorization r = _
          rw [Nat.factorization_prod_apply (fun p _ => by dsimp [z]; positivity : ∀ p ∈ n.primeFactors, z p ≠ 0)]
          exact Finset.sum_congr rfl fun p hp => (strip_component (e:=e p) (pos p hp) pr
            (fun h => exc (Or.inl h)) (fun h => exc (Or.inr h))).symm
        rw [eq]
        exact (Nat.factorization_le_iff_dvd pD.ne' (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr dn r
    · simp [Nat.factorization_eq_zero_of_not_prime D pr]
  let V := n.primeFactors \ U
  have vsub : V ⊆ n.primeFactors := Finset.sdiff_subset
  have vpos : 0 < ∏ p ∈ V,c p := Finset.prod_pos fun p hp => pc p (vsub hp)
  have ps : (∏ p ∈ U, (1+c p)) ≤ 2*out := by
    apply Nat.le_of_mul_le_mul_right _ vpos
    calc
      _ ≤ (∏ p ∈ U, (1+c p))*(∏ p ∈ V, (1+c p)) := by
        apply Nat.mul_le_mul_left
        exact Finset.prod_le_prod' (fun p _ => by omega)
      _ = 2*n := by rw [mul_comm,Finset.prod_sdiff us,all_s]
      _ = (2*out)*(∏ p ∈ V,c p) := by
        rw [←all_c,←Finset.prod_sdiff us (f:=c)]
        dsimp [out,V]; ring
  have pu : (∏ p ∈ U,z p) ≤ 2*out := by
    apply (Finset.prod_le_prod' (s:=U) (f:=z) (g:=fun p => 1+c p) ?_).trans ps
    intro p _
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (pos p (us ‹p ∈ U›)) (Nat.div_le_self ..)) _
  have whole : D ≤ M := Nat.le_of_dvd pM divides
  have upper : M ≤ (1+2^(low 2))*(∏ p ∈ J,z p)*(2*out) := by
    rw [show M = z 2*((∏ p ∈ J,z p)*(∏ p ∈ U,z p)) from decomp z,←mul_assoc]
    exact Nat.mul_le_mul_left _ pu
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*out by positivity)
  calc 2^e 2*(2*out) = D := by dsimp [D]; ring
       _ ≤ _ := whole.trans upper

/-- A bound for the largest normalized exceptional component suffices, with
no bound on the number or magnitude of the remaining prime factors. -/
theorem bounded_from_exceptional {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∈ n.primeFactors) (multiple : 17 ∣ n.factorization 2)
    (bound : ∀ r ∈ n.primeFactors, r ≠ 2 → (r=17 ∨ 17 ∣ r-1) →
      r^(n.factorization r / 17^((n.factorization r).factorization 17)) ≤ B) :
    n.factorization 2 ≤ 4*(B+1)^(B+1) := by
  classical
  let e := n.factorization
  let a := e 2
  let b := a/17^(a.factorization 17)
  let low (p : ℕ) := e p / 17^((e p).factorization 17)
  let J := (n.primeFactors.erase 2).filter (fun p => p=17 ∨ 17 ∣ p-1)
  have expo {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < e p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hit (p : ℕ) (hp : p ∈ J) : p^(low p) ≤ B :=
    bound p (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1) (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
      (Finset.mem_filter.mp hp).2
  have subset : J ⊆ Finset.range (B+1) := by
    intro p hp
    have full := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
    have pos := (Nat.prime_of_mem_primeFactors full).pos
    have hl : 1 ≤ low p := Nat.ordCompl_pos 17 (expo full).ne'
    have pB : p ≤ B := (show p ≤ p^(low p) by simpa using Nat.pow_le_pow_right pos hl).trans (hit p hp)
    exact Finset.mem_range.mpr (by omega)
  have count : J.card ≤ B+1 := by simpa using Finset.card_le_card subset
  have total : (∏ p ∈ J, (1+p^(low p))) ≤ (B+1)^(B+1) := by
    calc _ ≤ ∏ _p ∈ J, (B+1) := Finset.prod_le_prod' (fun p hp => by have := hit p hp; omega)
         _ = (B+1)^J.card := by simp
         _ ≤ _ := Nat.pow_le_pow_right (by omega) count
  have main : 2^a ≤ (1+2^b)*(B+1)^(B+1) :=
    (exceptional_bound hn even).trans (Nat.mul_le_mul_left _ total)
  have av : 1 ≤ a.factorization 17 :=
    (show Nat.Prime 17 by decide).factorization_pos_of_dvd (expo even).ne' multiple
  have ege := Nat.pow_le_pow_right (by decide : 0 < 17) av
  have eq : 17^(a.factorization 17)*b = a := Nat.ordProj_mul_ordCompl_eq_self a 17
  have bb : b+b ≤ a := by
    have := Nat.mul_le_mul_right b (show 2 ≤ 17^(a.factorization 17) by simpa using (show 2 ≤ 17^1 from by decide).trans ege)
    omega
  have ppos : 0 < 2^b := pow_pos (by decide) _
  have cancel : 2^(a-b) ≤ 2*(B+1)^(B+1) := by
    apply Nat.le_of_mul_le_mul_left _ ppos
    calc 2^b*2^(a-b) = 2^a := by rw [← pow_add]; congr 1; omega
         _ ≤ _ := main
         _ ≤ (2*2^b)*(B+1)^(B+1) := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have high := Nat.lt_two_pow_self (n := a-b)
  change a ≤ _
  omega

/-- Control only the simple prime divisors congruent to one modulo 102. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) → 
    ∀ r ∈ n.primeFactors, n.factorization r = 1 → r%102=1 → r ≤ B

/-- With the simple part of the exceptional support bounded, control the
prime powers remaining there after its exponents lose their full 17-parts. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) → 
    (∀ r ∈ n.primeFactors, n.factorization r = 1 → r%102=1 → r ≤ B) →
    ∀ r ∈ S, (r=17 ∨ 17 ∣ r-1) →
      r^(n.factorization r / 17^((n.factorization r).factorization 17)) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨B,hB⟩ h
  obtain ⟨C,hC⟩ := h B
  refine ⟨4*(max B C+1)^(max B C+1),?_⟩
  intro n hn S hs many thin three parity floor simple even seed npar receive
    phase s17 mul17 square levels witnesses off residue s5 s29 donors
  have boundB := hB n hn S hs many thin three parity floor simple even seed npar receive
    phase s17 mul17 square levels witnesses off residue s5 s29 donors
  have boundC := hC n hn S hs many thin three parity floor simple even seed npar receive
    phase s17 mul17 square levels witnesses off residue s5 s29 donors boundB
  have aeq := Nat.factorization_def n Nat.prime_two
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,(by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (show 1 ≤ n.factorization 2 by omega)
    simpa using this),hn.2.ne'⟩
  rw [← aeq]
  apply bounded_from_exceptional hn two (aeq ▸ mul17)
  intro r hr nr exc
  have pr := Nat.prime_of_mem_primeFactors hr
  by_cases one : n.factorization r = 1
  · have h3 := simple r hr nr one
    have hodd := Nat.odd_iff.mp (pr.odd_of_ne_two nr)
    have residue1 : r%102=1 := by rcases exc with rfl | h <;> omega
    have small := (boundB r hr one residue1).trans (le_max_left B C)
    simpa [one] using small
  · have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have rs := (hs r).mpr ⟨pr,nr,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization r)⟩
    exact (boundC r rs exc).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R2
