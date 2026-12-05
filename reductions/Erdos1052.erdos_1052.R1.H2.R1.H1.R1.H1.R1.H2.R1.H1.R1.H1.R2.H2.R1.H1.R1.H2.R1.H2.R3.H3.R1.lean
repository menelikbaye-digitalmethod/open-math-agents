import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib

/-!
# Effective support bounds in the small-prime branch of Erdős 1052

For k=2, the prime 53 cannot occur. For k=3, its presence forces 5 or 11.
The third step is the product estimate underlying this exclusion. The first
two steps ask only for a uniform bound on the number of support primes 1
modulo 3. At most five other primes can occur. Clearing each partial product
of (q+1)/q bounds every remaining denominator explicitly in terms of the
cardinality; the factor with denominator 2^p then gives a bound for p.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-6)*81*(∏ r ∈ T, r) →
    (5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T) → 53 ∉ T →
    (T.filter (fun r => r%3=2)).card ≤ 3 → (T.filter (fun r => r%3=1)).card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-9)*729*(∏ r ∈ T, r) →
    (5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T) → (53 ∈ T → 5 ∈ T ∨ 11 ∈ T) →
    (T.filter (fun r => r%3=2)).card ≤ 5 → (T.filter (fun r => r%3=1)).card ≤ C

def H3 : Prop :=
  ∀ p k : ℕ, 400 < p → 2 ≤ k → k ≤ 3 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ≠ 7 ∧ r ≠ 17) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) →
    53 ∈ T → (T.filter (fun r => r%3=2)).card + 3 ≤ 2*k → 5 ∈ T ∨ 11 ∈ T

section


/-- Telescoping the difference between the two products bounds it by a sum
of at most one reciprocal per denominator. All operations here are integral. -/
private theorem gap (s : Finset ℕ) (q : ℕ) (small : ∀ r ∈ s, q ≤ r + 1) :
    q * (∏ r ∈ s, (r+1)) ≤ q * (∏ r ∈ s, r) + s.card * (∏ r ∈ s, (r+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun r hr => small r (Finset.mem_insert_of_mem hr))
    have hl := small a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    let U := ∏ r ∈ s, (r+1)
    let V := ∏ r ∈ s, r
    change q * ((a+1)*U) ≤ q*(a*V) + (s.card+1)*((a+1)*U)
    change q*U ≤ q*V + s.card*U at h
    have h₁ := Nat.mul_le_mul_left a h
    have h₂ := Nat.mul_le_mul_right U hl
    nlinarith

/-- In a nonempty product with value A/B, its smallest denominator plus one is
at most A times the number of remaining factors. -/
private theorem first_bound {s : Finset ℕ} (hs : s.Nonempty) {A B : ℕ}
    (hB : 0 < B) (hp : ∀ r ∈ s, 0 < r)
    (eqn : A * (∏ r ∈ s, r) = B * (∏ r ∈ s, (r+1))) :
    s.min' hs + 1 ≤ A * s.card := by
  let m := s.min' hs + 1
  let U := ∏ r ∈ s, (r+1)
  let V := ∏ r ∈ s, r
  have hU : 0 < U := Finset.prod_pos fun r _ => Nat.succ_pos r
  have hlt : V < U := by
    apply Finset.prod_lt_prod
    · exact hp
    · intro r hr
      exact Nat.le_succ r
    · exact ⟨s.min' hs, s.min'_mem hs, Nat.lt_succ_self _⟩
  change A * V = B * U at eqn
  have hAB : B < A := by
    by_contra! h
    have := (Nat.mul_le_mul_right V h).trans_lt (Nat.mul_lt_mul_of_pos_left hlt hB)
    omega
  have g := gap s m (fun r hr => Nat.succ_le_succ (s.min'_le r hr))
  change m*U ≤ m*V + s.card*U at g
  have g' : (m*A)*U ≤ (m*B + A*s.card)*U := calc
    (m*A)*U = A*(m*U) := by ring
    _ ≤ A*(m*V + s.card*U) := Nat.mul_le_mul_left A g
    _ = m*(A*V) + A*s.card*U := by ring
    _ = (m*B + A*s.card)*U := by rw [eqn]; ring
  have reduced := (Nat.mul_le_mul_right_iff hU).mp g'
  have one := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hAB)
  change m ≤ A*s.card
  nlinarith

/-- With at most n+1 factors, *every* denominator is bounded explicitly. The
residual ratio after removing m is (A*m)/(B*(m+1)). -/
theorem denominator_bound (n : ℕ) (s : Finset ℕ) (A B : ℕ)
    (hcard : s.card ≤ n+1) (hA : 0 < A) (hB : 0 < B)
    (pos : ∀ r ∈ s, 0 < r)
    (eqn : A * (∏ r ∈ s, r) = B * (∏ r ∈ s, (r+1))) :
    ∀ r ∈ s, r ≤ (A*(n+1))^(2^n) := by
  classical
  induction n generalizing s A B with
  | zero =>
    intro r hr
    have single : s = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr, fun x hx =>
      Finset.card_le_one.mp hcard x hx r hr⟩
    subst s
    have b := first_bound (s := {r}) ⟨r, by simp⟩ hB pos eqn
    simpa using (show r ≤ A by simpa using (Nat.le_of_succ_le b))
  | succ n ih =>
    intro r hr
    let m := s.min' ⟨r,hr⟩
    let D := A*(n+2)
    have hmem : m ∈ s := s.min'_mem _
    have hfirst := first_bound ⟨r,hr⟩ hB pos eqn
    have hmin : m ≤ D := (Nat.le_of_succ_le hfirst).trans (Nat.mul_le_mul_left A hcard)
    have hD : 0 < D := Nat.mul_pos hA (by omega)
    by_cases e : r = m
    · rw [e]
      exact hmin.trans (Nat.le_self_pow (by positivity) _)
    · let t := s.erase m
      have rest : t.card ≤ n+1 := by
        dsimp [t]; rw [Finset.card_erase_of_mem hmem]; omega
      have restEq : (A*m)*(∏ j ∈ t, j) = (B*(m+1))*(∏ j ∈ t, (j+1)) := by
        have num := Finset.mul_prod_erase s (fun j => j) hmem
        have den := Finset.mul_prod_erase s (fun j => j+1) hmem
        simpa only [t, Nat.mul_assoc, num, den] using eqn
      have small := ih t (A*m) (B*(m+1)) rest (Nat.mul_pos hA (pos m hmem))
        (Nat.mul_pos hB (by omega)) (fun x hx => pos x (Finset.mem_of_mem_erase hx))
        restEq r (Finset.mem_erase.mpr ⟨e,hr⟩)
      have base : (A*m)*(n+1) ≤ D^2 := calc
        (A*m)*(n+1) = m*(A*(n+1)) := by ring
        _ ≤ D*D := Nat.mul_le_mul hmin (Nat.mul_le_mul_left A (by omega))
        _ = D^2 := by ring
      calc r ≤ ((A*m)*(n+1))^(2^n) := small
           _ ≤ (D^2)^(2^n) := Nat.pow_le_pow_left base _
           _ = (A*(n+1+1))^(2^(n+1)) := by rw [← pow_mul]; congr 1; ring

/-- Specialization to the exceptional branch of Erdős 1052. A bound on the
number of distinct primes alone gives an effective bound on the exponent. -/
theorem unitary_bound (p k : ℕ) (T : Finset ℕ) (hp : 400 < p) (hk : k ≤ 3)
    (primes : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (eqn : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    2^p ≤ (9^k*(T.card+1))^(2^T.card) := by
  have fresh : 2^p ∉ T := by
    intro h
    have hprime := (primes _ h).1
    have he : p = 1 := (hprime.pow_eq_iff.mp (show 2^p = 2^p from rfl)).2
    omega
  let S := insert (2^p) T
  have pos (r : ℕ) (hr : r ∈ S) : 0 < r := by
    rcases Finset.mem_insert.mp hr with e | h
    · rw [e]; positivity
    · exact (primes r h).1.pos
  have pow_eq : 8^k * 2^(p-3*k) = 2^p := calc
    8^k * 2^(p-3*k) = (2^3)^k * 2^(p-3*k) := by norm_num
    _ = 2^p := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have ratio : 9^k*(∏ r ∈ S, r) = 8^k*(∏ r ∈ S, (r+1)) := by
    simp only [S, Finset.prod_insert fresh]
    rw [eqn]
    calc 9^k*(2^p*(∏ r ∈ T, r)) =
        (8^k * 2^(p-3*k))*9^k*(∏ r ∈ T, r) := by rw [pow_eq]; ring
      _ = _ := by ring
  exact denominator_bound T.card S _ _ (by simp [S, fresh]) (by positivity) (by positivity)
    pos ratio (2^p) (Finset.mem_insert_self _ _)

/-- The factor of 3 in 2^p+1 consumes a unit of the 3-adic budget. A member
53 of the support costs three units because 53+1=54. -/
theorem residue_budget (p k : ℕ) (T : Finset ℕ) (oddp : Odd p)
    (primes : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (eqn : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    (T.filter (fun r => r % 3 = 2)).card + (if 53 ∈ T then 2 else 0) + 1 ≤ 2*k := by
  have z : (∏ r ∈ T, r).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro r hr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (primes r hr).1).mp hd
    have := (primes r hr).2
    omega
  have evalR : (2^(p-3*k)*9^k*(∏ r ∈ T, r)).factorization 3 = 2*k := by
    have nz : (∏ r ∈ T, r) ≠ 0 := (Finset.prod_pos fun r hr => (primes r hr).1.pos).ne'
    rw [Nat.factorization_mul (by positivity) nz, Finsupp.add_apply, z, add_zero,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have two : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have nine : (9 : ℕ).factorization 3 = 2 := by
      simpa using Nat.factorization_pow_self (n := 2) Nat.prime_three
    rw [two, nine]; omega
  have hd3 : 3 ∣ 2^p + 1 := by
    obtain ⟨a, h⟩ := oddp
    rw [h, pow_succ, pow_mul]
    have he : (2^2)^a % 3 = 1 := by norm_num [Nat.pow_mod]
    omega
  have first := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd3
  rw [← eqn, Nat.factorization_mul (Nat.succ_ne_zero _)
    (Finset.prod_pos fun r _ => Nat.succ_pos r).ne', Finsupp.add_apply,
    Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)] at evalR
  have weights : (T.filter (fun r => r%3=2)).card + (if 53 ∈ T then 2 else 0) ≤
      ∑ r ∈ T, (r+1).factorization 3 := by
    clear evalR eqn first hd3 z oddp primes
    induction T using Finset.induction_on with
    | empty => simp
    | @insert r t hrt ih =>
      rw [Finset.sum_insert hrt]
      by_cases e : r = 53
      · subst r
        have hv : 3 ≤ (54 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 54 ≠ 0)).mp (by decide)
        simp [Finset.filter_insert, hrt] at *
        omega
      · by_cases h : r % 3 = 2
        · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r)
              (show 3 ∣ r+1 by omega)
          simp [Finset.filter_insert, h, hrt, Ne.symm e] at *
          omega
        · simp [Finset.filter_insert, h, Ne.symm e] at *
          omega
  change 0 < (2^p+1).factorization 3 at first
  change (2^p+1).factorization 3 + (∑ r ∈ T, (r+1).factorization 3) = 2*k at evalR
  omega


private lemma card_split (T : Finset ℕ) (pr : ∀ r ∈ T, r.Prime ∧ 3 < r) :
    (T.filter (fun r => r % 3 = 1)).card + (T.filter (fun r => r % 3 = 2)).card = T.card := by
  have h : T.filter (fun r => ¬r%3=1) = T.filter (fun r => r%3=2) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr,ne⟩
      have hn : ¬3 ∣ r := fun d => by
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr r hr).1).mp d
        have := (pr r hr).2
        omega
      exact ⟨hr, by omega⟩
    · rintro ⟨hr,e⟩
      exact ⟨hr,by omega⟩
  rw [← h]
  exact Finset.card_filter_add_card_filter_not _

end

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3.H3 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ h53
  let N := max A B + 5
  refine ⟨(729*(N+1))^(2^N), ?_⟩
  intro p pp hp modp k hk hk' T pr eqn seed
  have pairs (r : ℕ) (hr : r ∈ T) := And.intro (pr r hr).1 (pr r hr).2.1
  have special (r : ℕ) (hr : r ∈ T) : r.Prime ∧ 3 < r ∧ r ≠ 7 ∧ r ≠ 17 := by
    obtain ⟨rp,gt,skip⟩ := pr r hr
    exact ⟨rp,gt,fun h => skip (by simp [h]), fun h => skip (by simp [h])⟩
  have budget := residue_budget p k T (pp.odd_of_ne_two (by omega)) pairs eqn
  have implies (h : 53 ∈ T) : 5 ∈ T ∨ 11 ∈ T := by
    apply h53 p k hp hk hk' T special eqn h
    simpa [h, Nat.add_assoc] using budget
  have kept : 5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T := by
    rcases seed with h | h | h | h | h <;> first | tauto | have := implies h; tauto
  let E := T.filter fun r => r % 3 = 2
  have b : E.card ≤ 2*k - 1 := by
    change E.card + _ + 1 ≤ 2*k at budget
    omega
  have split := card_split T pairs
  change _ + E.card = T.card at split
  have size : T.card ≤ N := by
    rcases (show k=2 ∨ k=3 by omega) with e | e
    · subst k
      have no53 : 53 ∉ T := by
        intro h
        have c : E.card ≤ 1 := by
          change E.card + _ + 1 ≤ 2*2 at budget
          rw [if_pos h] at budget
          omega
        have mem53 : 53 ∈ E := Finset.mem_filter.mpr ⟨h,by decide⟩
        rcases implies h with s | s
        · have mem5 : 5 ∈ E := Finset.mem_filter.mpr ⟨s,by decide⟩
          have bad := Finset.card_le_one.mp c 5 mem5 53 mem53
          omega
        · have mem11 : 11 ∈ E := Finset.mem_filter.mpr ⟨s,by decide⟩
          have bad := Finset.card_le_one.mp c 11 mem11 53 mem53
          omega
      have o := ha p pp hp modp T pr (by simpa using eqn) kept no53 (by simpa using b)
      dsimp [N]
      omega
    · subst k
      have o := hb p pp hp modp T pr (by simpa using eqn) kept implies (by simpa using b)
      dsimp [N]
      omega
  have h9 : 9^k ≤ 729 := by interval_cases k <;> decide
  calc
    p ≤ 2^p := p.lt_two_pow_self.le
    _ ≤ (9^k*(T.card+1))^(2^T.card) := unitary_bound p k T hp hk' pairs eqn
    _ ≤ _ := by gcongr <;> omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1
