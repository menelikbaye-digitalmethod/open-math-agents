import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

-- Credit: @jonathanbertholet

/-! Separate the finite minimum-prime classification from the normalized
equations for the surviving minima. Cancelling 61 and 73 uses one
old prime slot in either case. The balance cancellation follows the
neighboring profile in PR #82796. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1

open Finset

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

private theorem seed_free {a q : ℕ} (ha : a % 16 = 8)
    (pr : q.Prime) (h2 : q ≠ 2) (res : q % 16 ≠ 1) : ¬ q ∣ 2^a+1 := by
  intro bad
  obtain ⟨w, hw⟩ : 8 ∣ a := by omega
  have bad' : q ∣ (2^w)^(2^3)+1 := by
    rw [← pow_mul, show w*2^3 = 8*w by omega, ← hw]
    exact bad
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pr h2 bad'
  change q = k * 16 + 1 at hk
  apply res
  omega

private theorem ledger {a z D q : ℕ} {S : Finset ℕ} (pos : 0 < D) (qp : q.Prime) (qt : 2 < q) (seedFree : ¬ q ∣ 2^a+1)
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
  have seed := Nat.factorization_eq_zero_of_not_dvd seedFree
  have eq := congrArg (fun n : ℕ => n.factorization q) bal
  simp only [Nat.factorization_mul (by positivity : (2^a+1)*2^z ≠ 0) (prod_ne_zero_iff.mpr sn),
    Nat.factorization_mul (by positivity : 2^(a+1)*D ≠ 0) (prod_ne_zero_iff.mpr rn),
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by positivity : 2^z ≠ 0),
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) pos.ne',
    Finsupp.add_apply, Nat.factorization_prod_apply rn, Nat.factorization_prod_apply sn,
    r0, seed, zero2, Nat.zero_add, Nat.add_zero] at eq
  exact eq

/-- Classify the least remaining prime in the four-unit-valuation profile. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 0 →
    ∃ p ∈ R, (∀ q ∈ R, p ≤ q) ∧ p ∈ ({47,61,73,127} : Finset ℕ)

/-- Cancel 47, which consumes one factor of three. -/
def H2 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^34*(∏ r ∈ S,(r+1)) = 2^(a+1)*8603714673*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 3) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 1) →
    (∀ q ∈ ([23,31,37,47] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = 1) → a ≤ A

/-- Cancel 61 or 73. Each consumes one previously open odd-prime slot. -/
def H3 : Prop := ∃ A : ℕ, ∀ (p a : ℕ) (S : Finset ℕ), (p = 61 ∨ p = 73) →
    a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, p < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^31*(∏ r ∈ S,(r+1)) = 2^(a+1)*(if p = 61 then 1080631287 else 1083504033)*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 4) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 1) →
    (∀ q ∈ ([23,31,37,p] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = (if q = (if p = 61 then 31 else 37) then 0 else 1)) → a ≤ A

/-- Cancel 127, whose successor is a power of two. -/
def H4 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 127 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^37*(∏ r ∈ S,(r+1)) = 2^(a+1)*69745006179*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 4) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 1) →
    (∀ q ∈ ([23,31,37,127] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = 1) → a ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H4 := by
  rintro choose ⟨B2,h2⟩ ⟨B3,h3⟩ ⟨B4,h4⟩
  refine ⟨B2+B3+B4,?_⟩
  intro a R ha hlo sieve pr bal lock total small two
  have costSmall (r : ℕ) (m : r∈R) : (r+1).factorization 3 ≤ 1 := by
    by_contra! big
    have eq : (r+1).factorization 3 = 2 := by have := small r m; omega
    have hpos := Finset.card_pos.mpr
      (show (R.filter (fun q => (q+1).factorization 3=2)).Nonempty from
        ⟨r,Finset.mem_filter.mpr ⟨m,eq⟩⟩)
    omega
  obtain ⟨p,pm,least,choice⟩ := choose a R hlo
    (fun r m => ⟨(pr r m).1,(pr r m).2.1,(pr r m).2.2.2⟩)
    bal (fun r m => (lock r m).2.2) total small two
  have spec (r : ℕ) (hr : r ∈ R.erase p) : p < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) :=
    ⟨lt_of_le_of_ne (least r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm,
      (pr r (Finset.mem_of_mem_erase hr)).2⟩
  have sumAll := Finset.sum_erase_add R (fun r : ℕ => (r+1).factorization 3) pm
  rw [total] at sumAll
  simp only [Finset.mem_insert,Finset.mem_singleton] at choice
  rcases choice with rfl | rfl | rfl | rfl
  · have reduced := erase_balance pm (c:=3) (L':=2^34) (D':=8603714673)
      (by decide) (by decide) (by decide) bal
    have cp : (48 : ℕ).factorization 3 = 1 := by decide +kernel
    change (∑ r∈R.erase 47,(r+1).factorization 3) + (48 : ℕ).factorization 3 = 4 at sumAll
    rw [cp] at sumAll
    have bound := h2 a (R.erase 47) ha hlo sieve spec reduced
      (fun r m => lock r (Finset.mem_of_mem_erase m)) (by omega)
      (fun r m => costSmall r (Finset.mem_of_mem_erase m)) (by
        intro q hq
        have facts : q.Prime ∧ 2<q ∧ q≤47 ∧ q%16≠1 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        have noSeed := seed_free ha facts.1 (by have := facts.2.1; omega) facts.2.2.2
        rw [ledger (by decide : 0<8603714673) facts.1 facts.2.1 noSeed
          (fun r m => ⟨(spec r m).2.1,facts.2.2.1.trans_lt (spec r m).1⟩) reduced]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel)
    omega
  · have reduced := erase_balance pm (c:=31) (L':=2^31) (D':=1080631287)
      (by decide) (by decide) (by decide) bal
    have cp : (62 : ℕ).factorization 3 = 0 := by decide +kernel
    change (∑ r∈R.erase 61,(r+1).factorization 3) + (62 : ℕ).factorization 3 = 4 at sumAll
    rw [cp] at sumAll
    have bound := h3 61 a (R.erase 61) (Or.inl rfl) ha hlo sieve spec reduced
      (fun r m => lock r (Finset.mem_of_mem_erase m)) (by omega)
      (fun r m => costSmall r (Finset.mem_of_mem_erase m)) (by
        intro q hq
        have facts : q.Prime ∧ 2<q ∧ q≤61 ∧ q%16≠1 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        have noSeed := seed_free ha facts.1 (by have := facts.2.1; omega) facts.2.2.2
        rw [ledger (by decide : 0<1080631287) facts.1 facts.2.1 noSeed
          (fun r m => ⟨(spec r m).2.1,facts.2.2.1.trans_lt (spec r m).1⟩) reduced]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel)
    omega
  · have reduced := erase_balance pm (c:=37) (L':=2^31) (D':=1083504033)
      (by decide) (by decide) (by decide) bal
    have cp : (74 : ℕ).factorization 3 = 0 := by decide +kernel
    change (∑ r∈R.erase 73,(r+1).factorization 3) + (74 : ℕ).factorization 3 = 4 at sumAll
    rw [cp] at sumAll
    have bound := h3 73 a (R.erase 73) (Or.inr rfl) ha hlo sieve spec reduced
      (fun r m => lock r (Finset.mem_of_mem_erase m)) (by omega)
      (fun r m => costSmall r (Finset.mem_of_mem_erase m)) (by
        intro q hq
        have facts : q.Prime ∧ 2<q ∧ q≤73 ∧ q%16≠1 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        have noSeed := seed_free ha facts.1 (by have := facts.2.1; omega) facts.2.2.2
        rw [ledger (by decide : 0<1083504033) facts.1 facts.2.1 noSeed
          (fun r m => ⟨(spec r m).2.1,facts.2.2.1.trans_lt (spec r m).1⟩) reduced]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel)
    omega
  · have reduced := erase_balance pm (c:=1) (L':=2^37) (D':=69745006179)
      (by decide) (by decide) (by decide) bal
    have cp : (128 : ℕ).factorization 3 = 0 := by decide +kernel
    change (∑ r∈R.erase 127,(r+1).factorization 3) + (128 : ℕ).factorization 3 = 4 at sumAll
    rw [cp] at sumAll
    have bound := h4 a (R.erase 127) ha hlo sieve spec reduced
      (fun r m => lock r (Finset.mem_of_mem_erase m)) (by omega)
      (fun r m => costSmall r (Finset.mem_of_mem_erase m)) (by
        intro q hq
        have facts : q.Prime ∧ 2<q ∧ q≤127 ∧ q%16≠1 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        have noSeed := seed_free ha facts.1 (by have := facts.2.1; omega) facts.2.2.2
        rw [ledger (by decide : 0<69745006179) facts.1 facts.2.1 noSeed
          (fun r m => ⟨(spec r m).2.1,facts.2.2.1.trans_lt (spec r m).1⟩) reduced]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1
