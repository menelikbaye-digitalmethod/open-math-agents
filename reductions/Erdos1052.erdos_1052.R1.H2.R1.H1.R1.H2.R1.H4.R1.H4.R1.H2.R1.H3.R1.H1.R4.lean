import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
-- Binary component factorization and the finite complement argument are adapted from
-- the repeated-19 branch, reduction H1.R2.H3.R1. The binary seed itself can supply 257.

/-! Charge windows for inseparable successor chains in the repeated-257 branch. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R4

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem mem_binaryDescendants {a p : ℕ} {P : Finset ℕ} :
    p ∈ (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s))) ↔ p ∈ P ∧ (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p) := by
  classical
  simp

private theorem descendant_parent {a p : ℕ} {P : Finset ℕ}
    (h : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p)) :
    p ∣ 2 ^ a + 1 ∨ ∃ q ∈ P, (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r q) ∧ p ∣ q + 1 := by
  obtain ⟨r, hr, hd, path⟩ := h
  cases path with
  | refl => exact Or.inl hd
  | tail pre edge =>
    rename_i q
    have hq : q ∈ P := by
      cases pre with
      | refl => exact hr
      | tail _ edge' => exact edge'.1
    exact Or.inr ⟨q, hq, ⟨r, hr, hd, pre⟩, edge.2⟩

private theorem descendant_next {a p q : ℕ} {P : Finset ℕ}
    (h : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p)) (hq : q ∈ P) (hd : q ∣ p+1) :
    (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r q) := by
  obtain ⟨r, hr, hrd, path⟩ := h
  exact ⟨r, hr, hrd, path.tail ⟨hq, hd⟩⟩

private theorem factorization_simple_prod {A : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (q : ℕ) :
    (∏ p ∈ A, p).factorization q = if q ∈ A then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hA p hp).ne_zero)]
  calc
    ∑ p ∈ A, p.factorization q = ∑ p ∈ A, if p = q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p = q
      · subst q
        simp [(hA p hp).factorization_self]
      · have hz : p.factorization q = 0 := by
          by_contra hn
          exact h ((hA p hp).eq_of_factorization_pos hn)
        simp [h, hz]
    _ = _ := by simp

private theorem binary_component {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hCoreP : 257 ∉ P)
    (balance : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
    let X := (2 ^ a + 1) * ∏ p ∈ A, (p + 1)
    X = 2 ^ X.factorization 2 * 257 ^ X.factorization 257 * ∏ p ∈ A, p := by
  classical
  let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
  let X := (2 ^ a + 1) * ∏ p ∈ A, (p + 1)
  have hX : X ≠ 0 := by dsimp [X]; positivity
  have hsub : A ⊆ P := fun _ hp => (mem_binaryDescendants.mp hp).1
  have hA : ∀ p ∈ A, p.Prime := fun p hp => (hP p (hsub hp)).1
  have hApos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
  let K := ({257} : Finset ℕ)
  have hk : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ K :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨hchild, hroot, -, -, -, -, -, -⟩ := facts hP hk balance
  have htwo : (2 : ℕ) ∉ A := fun hm => (hP 2 (hsub hm)).2 rfl
  have hCoreA : (257 : ℕ) ∉ A := fun hm => hCoreP (hsub hm)
  have hXprod : X ∣ (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) := by
    have hd := Finset.prod_dvd_prod_of_subset A P (fun p => p + 1) hsub
    dsimp [X]
    exact mul_dvd_mul (dvd_mul_right (2 ^ a + 1) (1 + 257 ^ e)) hd
  have hmemb (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqCore : q ≠ 257) :
      q ∣ X ↔ q ∈ A := by
    constructor
    · intro hd
      have hz : q ∉ K := by simpa [K] using hqCore
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hp := hroot q hq hq2 hz hd
        exact mem_binaryDescendants.mpr ⟨hp, q, hp, hd, Relation.ReflTransGen.refl⟩
      · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
        obtain ⟨hpP, hpReach⟩ := mem_binaryDescendants.mp hp
        have hqP := hchild q hq hq2 hz p hpP hd
        exact mem_binaryDescendants.mpr ⟨hqP, descendant_next hpReach hqP hd⟩
    · intro hp
      rcases descendant_parent (mem_binaryDescendants.mp hp).2 with hd | ⟨p, hp, hreach, hd⟩
      · exact hd.mul_right _
      · have hpA : p ∈ A := mem_binaryDescendants.mpr ⟨hp, hreach⟩
        exact (hd.trans (Finset.dvd_prod_of_mem (fun t => t+1) hpA)).mul_left _
  have hpow (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqCore : q ≠ 257) :
      X.factorization q = if q ∈ A then 1 else 0 := by
    by_cases hm : q ∈ A
    · have h1 : 1 ≤ X.factorization q := by
        apply (hq.pow_dvd_iff_le_factorization hX).mp
        simpa using (hmemb q hq hq2 hqCore).mpr hm
      have h2 : ¬ 2 ≤ X.factorization q := by
        intro h
        apply S_sq hP hk balance hq hq2 (by simpa [K] using hqCore)
        rw [← pow_two]
        exact ((hq.pow_dvd_iff_le_factorization hX).mpr h).trans hXprod
      simp [hm]
      omega
    · exact by
        simp [hm, Nat.factorization_eq_zero_of_not_dvd (fun h => hm ((hmemb q hq hq2 hqCore).mp h))]
  change X = _
  apply Nat.eq_of_factorization_eq hX (by positivity)
  intro q
  rw [Nat.factorization_mul (a := 2 ^ X.factorization 2 * 257 ^ X.factorization 257)
      (by positivity) hApos.ne', Finsupp.add_apply,
    Nat.factorization_mul (a := 2 ^ X.factorization 2) (b := 257 ^ X.factorization 257)
      (by positivity) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, (show Nat.Prime 257 by norm_num).factorization_pow,
    factorization_simple_prod hA]
  by_cases hq2 : q = 2
  · subst q
    simp [htwo]
  by_cases hqCore : q = 257
  · subst q
    simp [hCoreA]
  have hzero : (Finsupp.single 2 (X.factorization 2)) q = 0 := by simp [Ne.symm hq2]
  have hzero' : (Finsupp.single 257 (X.factorization 257)) q = 0 := by simp [Ne.symm hqCore]
  rw [hzero, hzero', add_zero, zero_add]
  by_cases hq : q.Prime
  · exact hpow q hq hq2 hqCore
  have hnot : q ∉ A := fun hm => hq (hA q hm)
  simp [Nat.factorization_eq_zero_of_not_prime _ hq, hnot]

private theorem complementary_balance {a e : ℕ} {P A : Finset ℕ}
    (hA : A ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (balance : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (i j : ℕ)
    (hX : (2 ^ a + 1) * ∏ p ∈ A, (p + 1) = 2 ^ i * 257 ^ j * ∏ p ∈ A, p) :
    let B := P \ A
    (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) =
      2 ^ (a+1) * 257 ^ e * ∏ p ∈ B, p := by
  classical
  let B := P \ A
  have hAp : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hP p (hA hp)).pos
  have hsplit (f : ℕ → ℕ) : (∏ p ∈ B, f p) * ∏ p ∈ A, f p = ∏ p ∈ P, f p :=
    Finset.prod_sdiff hA
  change (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) = _
  apply Nat.eq_of_mul_eq_mul_right hAp
  calc
    _ = (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * ((2 ^ a + 1) * ∏ p ∈ A, (p + 1)) := by rw [hX]; ring
    _ = (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p+1) := by rw [← hsplit]; ring
    _ = _ := by rw [balance, ← hsplit]; ring

private theorem grade {a e : ℕ} {P A : Finset ℕ}
    (hA : A ⊆ P)
    (hP : ∀ p ∈ P, p.Prime)
    (balance : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (i j : ℕ)
    (hX : (2 ^ a + 1) * ∏ p ∈ A, (p + 1) = 2 ^ i * 257 ^ j * ∏ p ∈ A, p) :
    i ≤ a ∧ 257 ^ j < 2 ^ (a - i + 1) := by
  classical
  let B := P \ A
  have hB : B ⊆ P := Finset.sdiff_subset
  have hBp : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hP p (hB hp)).pos
  have hlB : ∏ p ∈ B, p ≤ ∏ p ∈ B, (p + 1) := Finset.prod_le_prod' fun p _ => by omega
  have hbal' : (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) =
      2 ^ (a+1) * 257 ^ e * ∏ p ∈ B, p :=
    complementary_balance hA hP balance i j hX
  have hstrict : 2 ^ i * 257 ^ j < 2 ^ (a + 1) := by
    have hpos : 0 < 2 ^ i * 257 ^ j := by positivity
    have hh : 257 ^ e * (∏ p ∈ B, p) < (1 + 257 ^ e) * ∏ p ∈ B, (p+1) :=
      calc
        _ < (1 + 257 ^ e) * ∏ p ∈ B, p := Nat.mul_lt_mul_of_pos_right (by omega) hBp
        _ ≤ _ := Nat.mul_le_mul_left _ hlB
    apply Nat.lt_of_mul_lt_mul_left (a := 257 ^ e * (∏ p ∈ B, p))
    calc
      _ < _ * (2 ^ i * 257 ^ j) := Nat.mul_lt_mul_of_pos_right hh hpos
      _ = _ := by rw [hbal']; ring
  have hi : i ≤ a := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ i by omega)
    exact (not_lt_of_ge (hh.trans (Nat.le_mul_of_pos_right _ (by positivity)))) hstrict
  have hia : a = i + (a-i) := by omega
  have hbase : (2 : ℕ) ^ a = 2 ^ i * 2 ^ (a-i) := by
    rw [← pow_add, ← hia]
  have hupper : 257 ^ j < 2 ^ (a-i+1) := by
    rw [pow_succ, hbase, mul_assoc, ← pow_succ] at hstrict
    exact Nat.lt_of_mul_lt_mul_left hstrict
  exact ⟨hi, hupper⟩


-- Removing primes can only decrease the product of the factors (p+1)/p.
private theorem subset_bound {M F : Finset ℕ} {u v w : ℕ} (hF : F ⊆ M)
    (hM : ∀ p ∈ M, 0 < p) (hv : 0 < v)
    (balance : (u+1) * (∏ p ∈ M, (p+1)) * v = w * ∏ p ∈ M, p) :
    u*v*(∏ p ∈ F, (p+1)) < w*(∏ p ∈ F, p) := by
  let C := M \ F
  have split (f : ℕ → ℕ) : (∏ p ∈ C, f p) * ∏ p ∈ F, f p = ∏ p ∈ M, f p :=
    Finset.prod_sdiff hF
  have hCp : 0 < ∏ p ∈ C, p := Finset.prod_pos fun p hp => hM p (Finset.mem_sdiff.mp hp).1
  have hCm : ∏ p ∈ C, p ≤ ∏ p ∈ C, (p+1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  have hlt : u * (∏ p ∈ C, p) < (u+1) * ∏ p ∈ C, (p+1) :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hCp).trans_le (Nat.mul_le_mul_left _ hCm)
  have hFp : 0 < ∏ p ∈ F, (p+1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ C, p)
  calc
    _ = (u*(∏ p ∈ C, p))*((∏ p ∈ F, (p+1))*v) := by ring
    _ < ((u+1)*(∏ p ∈ C, (p+1)))*((∏ p ∈ F, (p+1))*v) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hFp hv)
    _ = (u+1) * (∏ p ∈ M, (p+1)) * v := by rw [← split]; ring
    _ = _ := by rw [balance, ← split]; ring

private theorem window {a e i j : ℕ} {P A F G : Finset ℕ}
    (hA : A ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hF : F ⊆ A) (hG : G ⊆ P \ A) (hi : i ≤ a)
    (balance : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hX : (2 ^ a + 1) * ∏ p ∈ A, (p + 1) = 2 ^ i * 257 ^ j * ∏ p ∈ A, p) :
    (∏ p ∈ F, (p+1))*2^(a-i) < (∏ p ∈ F, p)*257^j ∧
    (∏ p ∈ G, (p+1))*257^j < (∏ p ∈ G, p)*2^(a-i+1) := by
  have left := subset_bound (u:=2^a) (v:=1) hF (fun p hp => (hP p (hA hp)).pos)
    (by decide) (by simpa only [mul_one] using hX)
  have hb := complementary_balance hA hP balance i j hX
  have right := subset_bound (u:=257^e) hG (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).pos)
    (show 0 < 2^i*257^j by positivity) (by simpa only [Nat.add_comm (257^e) 1] using hb)
  have hpow : (2:ℕ)^a = 2^i*2^(a-i) := by rw [←pow_add]; congr 1; omega
  rw [hpow] at left
  rw [pow_succ, hpow] at right
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
    convert left using 1 <;> ring
  · apply Nat.lt_of_mul_lt_mul_left (a := 257^e * 2^i)
    rw [pow_succ]
    convert right using 1 <;> ring

private theorem edge_same_side {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hCore : 257 ∉ P)
    (balance : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (hd : q ∣ p+1) :
    let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a+1 ∧
      Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
    p ∈ A ↔ q ∈ A := by
  classical
  obtain ⟨-, -, unique, root, -, -, -, -⟩ :=
    facts hP (prime_dvd_prime_pow (e:=e) (by norm_num : Nat.Prime 257)) balance
  have hk : q ∉ ({257} : Finset ℕ) := by
    intro h; exact hCore (Finset.mem_singleton.mp h ▸ hq)
  constructor
  · intro h
    exact mem_binaryDescendants.mpr ⟨hq, descendant_next (mem_binaryDescendants.mp h).2 hq hd⟩
  · intro h
    rcases descendant_parent (mem_binaryDescendants.mp h).2 with hseed | ⟨s,hs,hr,hsq⟩
    · exact False.elim (root _ (hP _ hq).1 (hP _ hq).2 hk hseed p hp hd)
    · have eq := unique _ (hP _ hq).1 (hP _ hq).2 hk p hp s hs hd hsq
      exact eq.symm ▸ mem_binaryDescendants.mpr ⟨hs,hr⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem small_charge_excluded (j : ℕ) (hj : j ≤ 1500) (hn : j ∉ ({186,312,391,577,703,889,1075,1201,1280} : Finset ℕ)) :
    let x := 257^j
    let t := (2:ℕ)^x.log2
    ∀ row ∈ ([(8388608, 4196191, 1, 1), (262144, 135361, 32, 31), (32768, 18817, 256, 223), (1024, 607, 8192, 6913), (8192, 6913, 1024, 607), (256, 223, 32768, 18817), (32, 31, 262144, 135361), (1, 1, 8388608, 4196191)] : List (ℕ × ℕ × ℕ × ℕ)),
      ¬ (row.1*t < row.2.1*x ∧ row.2.2.1*x < row.2.2.2*(2*t)) := by
  -- The rational approximation 5/889 supplies candidate exponents. Each
  -- comparison independently verifies the two powers of 2 bracketing 257^k.
  have finite_check : ∀ v : Fin 16, ∀ u : Fin 100,
      let k := 100*(v:ℕ)+(u:ℕ)
      (k > 1500 ∨ k ∈ ({186,312,391,577,703,889,1075,1201,1280} : Finset ℕ)) ∨
      let x := 257^k
      let t := (2:ℕ)^(8*k+(5*k)/889)
      (t ≤ x ∧ x < 2*t) ∧ ([(8388608, 4196191, 1, 1), (262144, 135361, 32, 31), (32768, 18817, 256, 223), (1024, 607, 8192, 6913), (8192, 6913, 1024, 607), (256, 223, 32768, 18817), (32, 31, 262144, 135361), (1, 1, 8388608, 4196191)] : List (ℕ × ℕ × ℕ × ℕ)).all
        (fun r => decide (¬ (r.1*t < r.2.1*x ∧ r.2.2.1*x < r.2.2.2*(2*t)))) = true := by
    decide +kernel
  have h := finite_check ⟨j/100, by omega⟩ ⟨j%100, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [show 100*(j/100)+j%100 = j by omega] at h
  obtain ⟨⟨lo,hi⟩,hr⟩ := h.resolve_left (fun h => h.elim (Nat.not_lt_of_ge hj) hn)
  have hx : (257:ℕ)^j ≠ 0 := by positivity
  have hlog : (257^j).log2 = 8*j+(5*j)/889 := by
    have l := (Nat.le_log2 hx).mpr lo
    have u := (Nat.log2_lt hx).mpr (show 257^j < 2^(8*j+(5*j)/889+1) by
      rw [pow_succ']; exact hi)
    omega
  dsimp only
  rw [hlog]
  exact fun row mem => of_decide_eq_true ((List.all_eq_true.mp hr) row mem)


-- Each case assigns the intact groups {607,19,5,3}, {223,7} and {31}
-- to one of the two components. The rows are reduced fractions.
private theorem chain_pruning {b j : ℕ} {P A : Finset ℕ}
    (win : ∀ {F G : Finset ℕ}, F ⊆ A → G ⊆ P \ A →
      (∏ p ∈ F, (p+1))*2^b < (∏ p ∈ F, p)*257^j ∧
      (∏ p ∈ G, (p+1))*257^j < (∏ p ∈ G, p)*2^(b+1))
    (hp : ∀ p ∈ ({3,5,7,19,31,223,607} : Finset ℕ), p ∈ P)
    (h35 : 3 ∈ A ↔ 5 ∈ A) (h519 : 5 ∈ A ↔ 19 ∈ A)
    (h19607 : 19 ∈ A ↔ 607 ∈ A) (h7223 : 7 ∈ A ↔ 223 ∈ A) (hj : j ≤ 1500) : j ∈ ({186,312,391,577,703,889,1075,1201,1280} : Finset ℕ) := by
  classical
  by_contra hn
  have h0 := win (F:=∅) (G:=∅) (Finset.empty_subset _) (Finset.empty_subset _)
  simp only [Finset.prod_empty, one_mul] at h0
  have hx : (257:ℕ)^j ≠ 0 := by positivity
  have blog : (257^j).log2 = b := by
    have h₁ := (Nat.le_log2 hx).2 h0.1.le
    have h₂ := (Nat.log2_lt hx).2 h0.2
    omega
  have block := small_charge_excluded j hj hn
  dsimp only at block
  rw [blog] at block
  have p3 : 3 ∈ P := hp 3 (by decide)
  have p5 : 5 ∈ P := hp 5 (by decide)
  have p19 : 19 ∈ P := hp 19 (by decide)
  have p607 : 607 ∈ P := hp 607 (by decide)
  have p7 : 7 ∈ P := hp 7 (by decide)
  have p223 : 223 ∈ P := hp 223 (by decide)
  have p31 : 31 ∈ P := hp 31 (by decide)
  by_cases h607 : 607 ∈ A <;> by_cases h223 : 223 ∈ A <;> by_cases h31 : 31 ∈ A
  · have h19 : 19 ∈ A := h19607.mpr h607
    have h5 : 5 ∈ A := h519.mpr h19
    have h3 : 3 ∈ A := h35.mpr h5
    have h7 : 7 ∈ A := h7223.mpr h223
    have w := win (F:={3,5,19,607,7,223,31}) (G:=∅) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, h7, h223, h31]) (Finset.empty_subset _)
    change 16735272960*2^b < 8371401045*257^j ∧ 1*257^j < 1*2^(b+1) at w
    rw [pow_succ] at w
    apply block (8388608,4196191,1,1) (by decide)
    change 8388608*2^b < 4196191*257^j ∧ 1*257^j < 1*(2*2^b)
    omega
  · have h19 : 19 ∈ A := h19607.mpr h607
    have h5 : 5 ∈ A := h519.mpr h19
    have h3 : 3 ∈ A := h35.mpr h5
    have h7 : 7 ∈ A := h7223.mpr h223
    have w := win (F:={3,5,19,607,7,223}) (G:={31}) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, h7, h223]) (by simp [h31, p31])
    change 522977280*2^b < 270045195*257^j ∧ 32*257^j < 31*2^(b+1) at w
    rw [pow_succ] at w
    apply block (262144,135361,32,31) (by decide)
    change 262144*2^b < 135361*257^j ∧ 32*257^j < 31*(2*2^b)
    omega
  · have h19 : 19 ∈ A := h19607.mpr h607
    have h5 : 5 ∈ A := h519.mpr h19
    have h3 : 3 ∈ A := h35.mpr h5
    have h7 : 7 ∉ A := fun h => h223 (h7223.mp h)
    have w := win (F:={3,5,19,607,31}) (G:={7,223}) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, h31]) (by simp [Finset.insert_subset_iff, h7, h223, p7, p223])
    change 9338880*2^b < 5362845*257^j ∧ 1792*257^j < 1561*2^(b+1) at w
    rw [pow_succ] at w
    apply block (32768,18817,256,223) (by decide)
    change 32768*2^b < 18817*257^j ∧ 256*257^j < 223*(2*2^b)
    omega
  · have h19 : 19 ∈ A := h19607.mpr h607
    have h5 : 5 ∈ A := h519.mpr h19
    have h3 : 3 ∈ A := h35.mpr h5
    have h7 : 7 ∉ A := fun h => h223 (h7223.mp h)
    have w := win (F:={3,5,19,607}) (G:={7,223,31}) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607]) (by simp [Finset.insert_subset_iff, h7, h223, h31, p7, p223, p31])
    change 291840*2^b < 172995*257^j ∧ 57344*257^j < 48391*2^(b+1) at w
    rw [pow_succ] at w
    apply block (1024,607,8192,6913) (by decide)
    change 1024*2^b < 607*257^j ∧ 8192*257^j < 6913*(2*2^b)
    omega
  · have h19 : 19 ∉ A := fun h => h607 (h19607.mp h)
    have h5 : 5 ∉ A := fun h => h19 (h519.mp h)
    have h3 : 3 ∉ A := fun h => h5 (h35.mp h)
    have h7 : 7 ∈ A := h7223.mpr h223
    have w := win (F:={7,223,31}) (G:={3,5,19,607}) (by simp [Finset.insert_subset_iff, h7, h223, h31]) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, p3, p5, p19, p607])
    change 57344*2^b < 48391*257^j ∧ 291840*257^j < 172995*2^(b+1) at w
    rw [pow_succ] at w
    apply block (8192,6913,1024,607) (by decide)
    change 8192*2^b < 6913*257^j ∧ 1024*257^j < 607*(2*2^b)
    omega
  · have h19 : 19 ∉ A := fun h => h607 (h19607.mp h)
    have h5 : 5 ∉ A := fun h => h19 (h519.mp h)
    have h3 : 3 ∉ A := fun h => h5 (h35.mp h)
    have h7 : 7 ∈ A := h7223.mpr h223
    have w := win (F:={7,223}) (G:={3,5,19,607,31}) (by simp [Finset.insert_subset_iff, h7, h223]) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, h31, p3, p5, p19, p607, p31])
    change 1792*2^b < 1561*257^j ∧ 9338880*257^j < 5362845*2^(b+1) at w
    rw [pow_succ] at w
    apply block (256,223,32768,18817) (by decide)
    change 256*2^b < 223*257^j ∧ 32768*257^j < 18817*(2*2^b)
    omega
  · have h19 : 19 ∉ A := fun h => h607 (h19607.mp h)
    have h5 : 5 ∉ A := fun h => h19 (h519.mp h)
    have h3 : 3 ∉ A := fun h => h5 (h35.mp h)
    have h7 : 7 ∉ A := fun h => h223 (h7223.mp h)
    have w := win (F:={31}) (G:={3,5,19,607,7,223}) (by simp [h31]) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, h7, h223, p3, p5, p19, p607, p7, p223])
    change 32*2^b < 31*257^j ∧ 522977280*257^j < 270045195*2^(b+1) at w
    rw [pow_succ] at w
    apply block (32,31,262144,135361) (by decide)
    change 32*2^b < 31*257^j ∧ 262144*257^j < 135361*(2*2^b)
    omega
  · have h19 : 19 ∉ A := fun h => h607 (h19607.mp h)
    have h5 : 5 ∉ A := fun h => h19 (h519.mp h)
    have h3 : 3 ∉ A := fun h => h5 (h35.mp h)
    have h7 : 7 ∉ A := fun h => h223 (h7223.mp h)
    have w := win (F:=∅) (G:={3,5,19,607,7,223,31}) (Finset.empty_subset _) (by simp [Finset.insert_subset_iff, h3, h5, h19, h607, h7, h223, h31, p3, p5, p19, p607, p7, p223, p31])
    change 1*2^b < 1*257^j ∧ 16735272960*257^j < 8371401045*2^(b+1) at w
    rw [pow_succ] at w
    apply block (1,1,8388608,4196191) (by decide)
    change 1*2^b < 1*257^j ∧ 8388608*257^j < 4196191*(2*2^b)
    omega

private theorem complement_card_le {B : Finset ℕ} {a e i j : ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hbal : (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) =
      2 ^ (a+1) * 257 ^ e * ∏ p ∈ B, p) :
    B.card ≤ a-i := by
  have hcore : 2 ∣ (1 + 257 ^ e) := by
    apply Nat.dvd_of_mod_eq_zero
    have he := (show 257 ≡ 1 [MOD 2] by decide).pow e
    rw [one_pow] at he
    rw [Nat.add_mod, (show 257 ^ e % 2 = 1 from he)]
  have hprod : 2 ^ B.card ∣ ∏ p ∈ B, (p+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpodd := Nat.odd_iff.mp ((hB p hp).1.odd_of_ne_two (hB p hp).2)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hd : 2 ^ (B.card + 1 + i) ∣ (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) := by
    rw [pow_add, pow_succ']
    exact mul_dvd_mul (mul_dvd_mul hcore hprod) (dvd_mul_right _ _)
  rw [hbal] at hd
  have hBpos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB p hp).1.pos
  have hd' := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by positivity : 2 ^ (a+1) * 257 ^ e * (∏ p ∈ B, p) ≠ 0)).mp hd
  have h2B : 2 ∉ B := fun h2 => (hB 2 h2).2 rfl
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, (show Nat.Prime 257 by norm_num).factorization_pow,
    factorization_simple_prod (fun p hp => (hB p hp).1)] at hd'
  simp [h2B] at hd'
  omega

private theorem complement_abundancy {B : Finset ℕ} {a e i j : ℕ}
    (hB : ∀ p ∈ B, p.Prime) (hi : i ≤ a) (hnot : 257 ^ e ∉ B)
    (hbal : (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) =
      2 ^ (a+1) * 257 ^ e * ∏ p ∈ B, p) :
    ∏ p ∈ insert (257 ^ e) B, (1 + (p : ℝ)⁻¹) = (2 : ℝ) ^ (a-i+1) / 257 ^ j := by
  have hp (p : ℕ) (hp : p ∈ insert (257 ^ e) B) : (0 : ℝ) < p := by
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]
      positivity
    · exact_mod_cast (hB p h).pos
  have hw (p : ℕ) (hp' : p ∈ insert (257 ^ e) B) :
      1 + (p : ℝ)⁻¹ = (1 + (p : ℝ)) / (p : ℝ) := by
    field_simp [(hp p hp').ne']; ring
  have hpos : 0 < ∏ p ∈ insert (257 ^ e) B, (p : ℝ) := Finset.prod_pos hp
  rw [Finset.prod_congr rfl hw, Finset.prod_div_distrib]
  apply (div_eq_div_iff hpos.ne' (by positivity : (257 : ℝ) ^ j ≠ 0)).2
  rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
  have hnorm : (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * 257 ^ j =
      2 ^ (a-i+1) * 257 ^ e * ∏ p ∈ B, p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
    calc
      _ = (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) := by ring
      _ = _ := by
        rw [hbal, show a+1 = i+(a-i+1) by omega, pow_add]
        ring
  push_cast
  have hh := congrArg (fun x : ℕ => (x : ℝ)) hnorm
  push_cast at hh
  simpa only [add_comm (1 : ℝ), mul_assoc] using hh

/-- The normalized binary charge must place the whole 19, 5, 3 chain on one
side. When 607, 223, 7 and 31 occur, the three resulting groups give eight
possible intervals. -/
theorem chain_windows {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n) (h19 : 19 ∣ n) :
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
  let X := (2^a+1) * ∏ p ∈ A, (p+1)
  let i := X.factorization 2
  let j := X.factorization 257
  let b := a-i
  i ≤ a ∧ 2^b < 257^j ∧
    ((1+257^(n.factorization 257))*(∏ p ∈ P \ A, (p+1))*(2^i*257^j) =
      2^(a+1)*257^(n.factorization 257)*∏ p ∈ P \ A, p) ∧
    ((32*2^b < 19*257^j ∧ 257^j < 2^(b+1)) ∨
      (2^b < 257^j ∧ 16*257^j < 19*2^b)) ∧ (7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → j ≤ 1500 → j ∈ ({186,312,391,577,703,889,1075,1201,1280} : Finset ℕ)) := by
  classical
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
  let X := (2^a+1) * ∏ p ∈ A, (p+1)
  let i := X.factorization 2
  let j := X.factorization 257
  let b := a-i
  let e := n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p) at E
  have hCore : 257 ∉ P := by simp [P]
  have sub : A ⊆ P := Finset.filter_subset _ _
  have hp := fun p hp => (hP p hp).1
  have hX := binary_component hP hCore E
  change (2^a+1)*(∏ p ∈ A, (p+1)) = 2^i*257^j*(∏ p ∈ A, p) at hX
  obtain ⟨hi,_⟩ := grade sub hp E i j hX
  have win := fun {F G : Finset ℕ} (hf : F ⊆ A) (hg : G ⊆ P \ A) => window sub hp hf hg hi E hX
  have h0 := win (F:=∅) (G:=∅) (Finset.empty_subset _) (Finset.empty_subset _)
  simp only [Finset.prod_empty, one_mul] at h0
  refine ⟨hi, h0.1, complementary_balance sub hp E i j hX, ?_⟩
  have mem {q : ℕ} (hq : q.Prime) (h2 : q≠2) (hk : q≠257) (hd : q∣n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨h2,Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩⟩, by simpa using hk⟩
  have p5 := mem (by norm_num) (by decide) (by decide) h5
  have p19 := mem (by norm_num) (by decide) (by decide) h19
  have child := (facts hP (prime_dvd_prime_pow (e:=e) hz) E).1
  have p3 : 3 ∈ P := child 3 (by norm_num) (by decide) (by decide) 5 p5 (by decide)
  have e35 : 3 ∈ A ↔ 5 ∈ A := (edge_same_side hP hCore E p5 p3 (by decide)).symm
  have e519 : 5 ∈ A ↔ 19 ∈ A := (edge_same_side hP hCore E p19 p5 (by decide)).symm
  constructor
  · change (32*2^b < 19*257^j ∧ 257^j < 2^(b+1)) ∨ (2^b < 257^j ∧ 16*257^j < 19*2^b)
    by_cases x : 19 ∈ A
    · have y := e519.mpr x
      have z := e35.mpr y
      have w := win (F:={3,5,19}) (G:=∅) (by simp [Finset.insert_subset_iff,x,y,z])
        (Finset.empty_subset _)
      change 480*2^b < 285*257^j ∧ 1*257^j < 1*2^(b+1) at w
      exact Or.inl ⟨by omega, by omega⟩
    · have y : 5 ∉ A := fun h => x (e519.mp h)
      have z : 3 ∉ A := fun h => y (e35.mp h)
      have w := win (F:=∅) (G:={3,5,19}) (Finset.empty_subset _)
        (by simp [Finset.insert_subset_iff,p3,p5,p19,x,y,z])
      change 1*2^b < 1*257^j ∧ 480*257^j < 285*2^(b+1) at w
      rw [pow_succ] at w
      exact Or.inr ⟨by omega, by omega⟩
  · intro h7 h31 h223 h607
    have p7 := mem (by norm_num) (by decide) (by decide) h7
    have p31 := mem (by norm_num) (by decide) (by decide) h31
    have p223 := mem (by norm_num) (by decide) (by decide) h223
    have p607 := mem (by norm_num) (by decide) (by decide) h607
    apply chain_pruning (b:=b) (P:=P) (A:=A) win _ e35 e519
      (edge_same_side hP hCore E p607 p19 (by decide)).symm
      (edge_same_side hP hCore E p223 p7 (by decide)).symm
    simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using
      (show 3 ∈ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 19 ∈ P ∧ 31 ∈ P ∧ 223 ∈ P ∧ 607 ∈ P from
        ⟨p3,p5,p7,p19,p31,p223,p607⟩)

/-- Bounded binary charge bounds the exponent of the repeated prime. -/
theorem bounded_charge_bounds_exponent (J : ℕ) :
    ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) → 5 ∣ n → 19 ∣ n →
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
  let X := (2^a+1) * ∏ p ∈ A, (p+1)
  X.factorization 257 ≤ J → n.factorization 257 ≤ E := by
  classical
  let families (b j k : ℕ) : Set (Finset ℕ) :=
    {T | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧
      ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = (2 : ℝ) ^ (b+1) / 257 ^ j}
  let sets := ⋃ b ∈ Set.Iic (257 ^ J), ⋃ j ∈ Set.Iic J, ⋃ k ∈ Set.Iic (257 ^ J + 1),
    families b j k
  have hf : sets.Finite :=
    (Set.finite_Iic _).biUnion fun b _ =>
      (Set.finite_Iic _).biUnion fun j _ =>
        (Set.finite_Iic _).biUnion fun k _ =>
          OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv k _
  have hf' := hf.biUnion fun T _ => T.finite_toSet
  obtain ⟨E, hE⟩ := hf'.bddAbove
  refine ⟨E, fun n hn hS h5 h19 hJ => ?_⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
  let X := (2^a+1) * ∏ p ∈ A, (p+1)
  let i := X.factorization 2
  let j := X.factorization 257
  let b := a-i
  let B := P \ A
  let e := n.factorization 257
  have hB (p : ℕ) (hp : p ∈ B) : p.Prime ∧ p ≠ 2 := by
    have hpP := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP),
      Finset.ne_of_mem_erase hpP⟩
  have hnotCore : 257 ∉ B := by simp [B, P]
  have he : e ≠ 0 := by
    have hp := ((hS 257).mpr rfl).2.2
    have hp' := ((show Nat.Prime 257 by norm_num).pow_dvd_iff_le_factorization hn.2.ne').mp hp
    exact (zero_lt_two.trans_le hp').ne'
  have hnot : 257 ^ e ∉ B := by
    intro hh
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) (hB _ hh).1).mp
      (dvd_pow_self _ he)
    exact hnotCore (heq.symm ▸ hh)
  obtain ⟨hi, hlo, hbal, _, _⟩ := chain_windows hn hS h5 h19
  change 2 ^ b < 257 ^ j at hlo
  change i ≤ a at hi
  change (1 + 257 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 257 ^ j) =
    2 ^ (a+1) * 257 ^ e * ∏ p ∈ B, p at hbal
  have hb : b ≤ 257 ^ J := by
    have hb₂ := Nat.lt_pow_self (n := b) (by decide : 1 < 2)
    have hj : 257 ^ j ≤ 257 ^ J := Nat.pow_le_pow_right (by decide : 0 < 257) hJ
    omega
  let T := insert (257 ^ e) B
  have hTcard : T.card ≤ 257 ^ J + 1 := by
    have hc := complement_card_le hB hbal
    rw [show T.card = B.card + 1 from Finset.card_insert_of_notMem hnot]
    omega
  have hTpos (p : ℕ) (hp : p ∈ T) : 0 < p := by
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]
      positivity
    · exact (hB p h).1.pos
  have hT : T ∈ sets := by
    simp only [sets, Set.mem_iUnion, Set.mem_Iic]
    exact ⟨b, hb, j, hJ, T.card, hTcard, rfl, hTpos,
      complement_abundancy (fun p hp => (hB p hp).1) hi hnot hbal⟩
  have hx : 257 ^ e ≤ E := hE (Set.mem_biUnion (x := T) hT (Finset.mem_insert_self _ _))
  exact (Nat.lt_pow_self (by decide : 1 < 257)).le.trans hx


/-- Bound the binary contribution only in the two admissible windows, with
the conditional lower bound when all four additional primes occur. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 → 5 ∣ n → 19 ∣ n →
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
  let X := (2^a+1) * ∏ p ∈ A, (p+1)
  let i := X.factorization 2
  let j := X.factorization 257
  let b := a-i
  ((32*2^b < 19*257^j ∧ 257^j < 2^(b+1)) ∨
      (2^b < 257^j ∧ 16*257^j < 19*2^b)) → (7 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → j ≤ 1500 → j ∈ ({186,312,391,577,703,889,1075,1201,1280} : Finset ℕ)) → j ≤ J

/-- Bound the exponent of 2 with the exponent of 257 fixed. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 = e → e % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨J,hJ⟩ h₂
  obtain ⟨E,hE⟩ := bounded_charge_bounds_exponent J
  let B : ℕ → ℕ := fun e => Classical.choose (h₂ e)
  refine ⟨(Finset.range (E+1)).sup B, ?_⟩
  intro n hn hs he ha h5 h19
  obtain ⟨_, _, _, windows, threshold⟩ := chain_windows hn hs h5 h19
  have cap := hE n hn hs h5 h19 (hJ n hn hs he ha h5 h19 windows threshold)
  have member : n.factorization 257 ∈ Finset.range (E+1) := Finset.mem_range.mpr (by omega)
  have hb : padicValNat 2 n ≤ B (n.factorization 257) :=
    Classical.choose_spec (h₂ (n.factorization 257)) n hn hs rfl he ha h5 h19
  exact hb.trans (Finset.le_sup member)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R4
