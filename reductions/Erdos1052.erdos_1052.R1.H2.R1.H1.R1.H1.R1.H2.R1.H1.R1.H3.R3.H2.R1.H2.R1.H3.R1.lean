import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

/-! The two-one-one successor profile for the 23,31 branch. The finite-search
step excludes 47 and all minima beyond 73. Cancelling each possible minimum
gives three normalized equations. The finite primes with odd order after taking
the eighth power cannot divide the seed, so their exact successor valuations
are known in each new equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1
open Finset
open scoped Classical

private theorem erase_balance {R : Finset ℕ} {p x y L D L' D' c : ℕ} (pm : p ∈ R)
    (pos : 0 < c) (left : L*(p+1) = c*L') (right : D*p=c*D')
    (bal : x*L*(∏ r ∈ R, (r+1)) = y*D*(∏ r ∈ R, r)) :
    x*L'*(∏ r ∈ R.erase p, (r+1)) = y*D'*(∏ r ∈ R.erase p, r) := by
  rw [← prod_erase_mul R (fun r => r+1) pm, ← prod_erase_mul R (fun r => r) pm] at bal
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = x*(c*L')*(∏ r ∈ R.erase p, (r+1)) := by ring
    _ = x*L*((∏ r ∈ R.erase p, (r+1))*(p+1)) := by rw [← left]; ring
    _ = y*D*((∏ r ∈ R.erase p, r)*p) := bal
    _ = y*(c*D')*(∏ r ∈ R.erase p, r) := by rw [← right]; ring
    _ = _ := by ring

private theorem no_seed {a q : ℕ} (ha : a % 16 = 8) (hq : 2 < q)
    (ord : 2 ^ 27720 ≡ 1 [MOD q]) : ¬ q ∣ 2 ^ a + 1 := by
  obtain ⟨w, hw⟩ : 8 ∣ a := by omega
  have cyc : 2^(a*3465) ≡ 1 [MOD q] := by
    rw [show a*3465 = 27720*w by rw [hw]; ring, pow_mul]
    simpa only [one_pow] using ord.pow w
  intro d
  have od : Odd (3465 : ℕ) := by decide
  have dd : q ∣ 2^(a*3465)+1 := by
    rw [pow_mul]
    exact d.trans (by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (2^a) 1)
  have bad := cyc.add_right 1
  change (2^(a*3465)+1)%q = 2%q at bad
  rw [Nat.mod_eq_zero_of_dvd dd,Nat.mod_eq_of_lt hq] at bad
  omega

private theorem ledger {a z D q : ℕ} {S : Finset ℕ} (pos : 0 < D) (ha : a % 16 = 8)
    (qp : q.Prime) (qt : 2 < q) (ord : 2^27720 ≡ 1 [MOD q])
    (pr : ∀ r ∈ S, r.Prime ∧ q < r)
    (bal : (2^a+1)*2^z*(∏ r ∈ S,(r+1)) = 2^(a+1)*D*(∏ r ∈ S,r)) :
    (∑ r ∈ S, (r+1).factorization q) = D.factorization q := by
  have rn (r : ℕ) (hr : r ∈ S) : r ≠ 0 := (pr r hr).1.ne_zero
  have sn (r : ℕ) (_ : r ∈ S) : r+1 ≠ 0 := by omega
  have r0 : (∑ r ∈ S, r.factorization q) = 0 := by
    apply sum_eq_zero
    intro r hr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq qp (pr r hr).1).mp d
    exact (pr r hr).2.ne eq
  have zero2 (k : ℕ) : (2^k).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (Nat.le_of_dvd (by decide : 0 < 2) (qp.dvd_of_dvd_pow d)).not_gt qt)
  have seed := Nat.factorization_eq_zero_of_not_dvd (no_seed ha qt ord)
  have eq := congrArg (fun n : ℕ => n.factorization q) bal
  simp only [Nat.factorization_mul (by positivity : (2^a+1)*2^z ≠ 0) (prod_ne_zero_iff.mpr sn),
    Nat.factorization_mul (by positivity : 2^(a+1)*D ≠ 0) (prod_ne_zero_iff.mpr rn),
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by positivity : 2^z ≠ 0),
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) pos.ne',
    Finsupp.add_apply, Nat.factorization_prod_apply rn, Nat.factorization_prod_apply sn,
    r0, seed, zero2, Nat.zero_add, Nat.add_zero] at eq
  exact eq

/-- Classify the least residual prime for the whole two-one-one profile. -/
def H1 : Prop := ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1 →
    ∃ p ∈ ([61,71,73] : List ℕ), p ∈ R ∧ ∀ r ∈ R, p ≤ r

/-- Bound the exponent in the normalized minimum-61 equation. -/
def H2 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^31*(∏ r ∈ S,(r+1)) = 2^(a+1)*1080631287*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 4) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 2) →
    (S.filter (fun r => (r+1).factorization 3 = 2)).card = 1 →
    (∀ q ∈ ([23,31,37,61] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = (if q = 31 then 0 else 1)) → a ≤ A

/-- Bound the exponent in the normalized minimum-71 equation. -/
def H3 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 71 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^33*(∏ r ∈ S,(r+1)) = 2^(a+1)*4332366963*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 2) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 2) →
    (S.filter (fun r => (r+1).factorization 3 = 2)).card = 0 →
    (∀ q ∈ ([23,31,37,71] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = 1) → a ≤ A

/-- Bound the exponent in the normalized minimum-73 equation. -/
def H4 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 73 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^31*(∏ r ∈ S,(r+1)) = 2^(a+1)*1083504033*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 4) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 2) →
    (S.filter (fun r => (r+1).factorization 3 = 2)).card = 1 →
    (∀ q ∈ ([23,31,37,73] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = (if q = 37 then 0 else 1)) → a ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H3 := by
  rintro select ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max A (max B D),?_⟩
  intro a R ha lo sieve pr bal lock sum3 small two
  obtain ⟨p,choice,pm,least⟩ := select a R lo pr bal lock sum3 small two
  have spec (r : ℕ) (hr : r ∈ R.erase p) : p < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) :=
    ⟨lt_of_le_of_ne (least r (mem_of_mem_erase hr)) (ne_of_mem_erase hr).symm,
      (pr r (mem_of_mem_erase hr)).2⟩
  have sumAll := sum_erase_add R (fun r : ℕ => (r+1).factorization 3) pm
  rw [sum3] at sumAll
  have countAll : ((R.erase p).filter (fun r => (r+1).factorization 3 = 2)).card +
      (if (p+1).factorization 3 = 2 then 1 else 0) = 1 := by
    rw [filter_erase]
    split_ifs with h
    · rw [card_erase_add_one (mem_filter.mpr ⟨pm,h⟩),two]
    · have no : p ∉ R.filter (fun r => (r+1).factorization 3 = 2) := fun m => h (mem_filter.mp m).2
      rw [erase_eq_of_notMem no,Nat.add_zero,two]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with rfl | rfl | rfl
  · have reduced := erase_balance pm (c := 31) (L' := 2^31) (D' := 1080631287)
        (by decide) (by decide) (by decide) bal
    have v : (61+1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [v] at sumAll
    have usedTwo : (if (61+1 : ℕ).factorization 3 = 2 then 1 else 0) = 0 := by decide +kernel
    rw [usedTwo] at countAll
    refine Nat.le_trans (m := A) ?_ (le_max_left _ _)
    apply hA a (R.erase 61) ha lo sieve spec reduced
      (fun r m => lock r (mem_of_mem_erase m)) (by omega)
      (fun r m => small r (mem_of_mem_erase m)) (by clear * - countAll; omega)
    intro q hq
    have qp : q.Prime ∧ 2 < q ∧ q ≤ 61 ∧ 2^27720 ≡ 1 [MOD q] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
    rw [ledger (by decide : 0 < 1080631287) ha qp.1 qp.2.1 qp.2.2.2
      (fun r m => ⟨(spec r m).2.1,qp.2.2.1.trans_lt (spec r m).1⟩) reduced]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  · have reduced := erase_balance pm (c := 9) (L' := 2^33) (D' := 4332366963)
        (by decide) (by decide) (by decide) bal
    have v : (71+1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [v] at sumAll
    have usedTwo : (if (71+1 : ℕ).factorization 3 = 2 then 1 else 0) = 1 := by decide +kernel
    rw [usedTwo] at countAll
    refine Nat.le_trans (m := B) ?_ ((le_max_left _ _).trans (le_max_right _ _))
    apply hB a (R.erase 71) ha lo sieve spec reduced
      (fun r m => lock r (mem_of_mem_erase m)) (by omega)
      (fun r m => small r (mem_of_mem_erase m)) (by clear * - countAll; omega)
    intro q hq
    have qp : q.Prime ∧ 2 < q ∧ q ≤ 71 ∧ 2^27720 ≡ 1 [MOD q] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
    rw [ledger (by decide : 0 < 4332366963) ha qp.1 qp.2.1 qp.2.2.2
      (fun r m => ⟨(spec r m).2.1,qp.2.2.1.trans_lt (spec r m).1⟩) reduced]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  · have reduced := erase_balance pm (c := 37) (L' := 2^31) (D' := 1083504033)
        (by decide) (by decide) (by decide) bal
    have v : (73+1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [v] at sumAll
    have usedTwo : (if (73+1 : ℕ).factorization 3 = 2 then 1 else 0) = 0 := by decide +kernel
    rw [usedTwo] at countAll
    refine Nat.le_trans (m := D) ?_ ((le_max_right _ _).trans (le_max_right _ _))
    apply hD a (R.erase 73) ha lo sieve spec reduced
      (fun r m => lock r (mem_of_mem_erase m)) (by omega)
      (fun r m => small r (mem_of_mem_erase m)) (by clear * - countAll; omega)
    intro q hq
    have qp : q.Prime ∧ 2 < q ∧ q ≤ 73 ∧ 2^27720 ≡ 1 [MOD q] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
    rw [ledger (by decide : 0 < 1083504033) ha qp.1 qp.2.1 qp.2.2.2
      (fun r m => ⟨(spec r m).2.1,qp.2.2.1.trans_lt (spec r m).1⟩) reduced]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1
