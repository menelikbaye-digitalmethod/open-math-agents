import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1
-- Credit: @7fff-zip
/-!
Only the tree hanging from 2^a + 1 matters.  Write a for the exponent of 2 and e for the
exponent of 17, and call a simple prime q a descendant of a prime r when q is reached from r
through edges x -> y with y a prime other than 2 and 17 dividing x + 1.  Let D be the simple
primes descending from a prime of 1 + 17^e and D' the others; every prime of D' descends from a
prime of 2^a + 1.  Every prime of D divides (1 + 17^e) * prod_(p in D) (p + 1), so cancelling
prod_(q in D) q in the balance shows that (2^a + 1) * prod_(q in D') (q + 1) divides
2^(a+1) * 17^e * prod_(q in D') q.  Comparing sizes,
  2^a < 2^(sum over D' of v_2(q + 1)) * 17^(v_17(2^a + 1) + sum over D' of v_17(q + 1)).
Hence a < B1 + 5 * B2 as soon as the tree of 2^a + 1 produces at most B1 factors 2 (H1) and,
together with 2^a + 1 itself, at most B2 factors 17 (H2).  The lemmas are stated for a general
prime z in place of 17 and for any such family D.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    ∀ T ⊆ n.primeFactors, (∀ q ∈ T, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r q) →
    ∑ q ∈ T, (q + 1).factorization 2 ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    ∀ T ⊆ n.primeFactors, (∀ q ∈ T, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r q) →
    (2 ^ padicValNat 2 n + 1).factorization 17 + ∑ q ∈ T, (q + 1).factorization 17 ≤ B

-- Any prime other than 2 and z dividing the left side of the balance is one of the simple primes.
theorem mem_of_dvd_left {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hqz : q ≠ z)
    (hd : q ∣ (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1)) : q ∈ P := by
  rw [balance] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))).elim
    · exact (hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow h))).elim
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]
    exact hp

-- Everything reachable from a prime of 1 + z^e is one of the simple primes.
theorem reach_mem {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    {r q : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hrz : r ≠ z) (root : r ∣ 1 + z ^ e)
    (path : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r q) :
    q ∈ P := by
  induction path with
  | refl =>
    exact mem_of_dvd_left hz hP balance hr h2 hrz
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right root _) _)
  | tail _ edge ih =>
    exact mem_of_dvd_left hz hP balance edge.1 edge.2.1 edge.2.2.1
      (dvd_mul_of_dvd_right (edge.2.2.2.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) ih)) _)

-- A simple prime with no source would have a larger predecessor that has none either.
theorem source_cover {A B C z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (balance : A * B * ∏ p ∈ P, (p + 1) = C * ∏ p ∈ P, p) (q : ℕ) (hq : q ∈ P) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ (r ∣ A ∨ r ∣ B) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r q := by
  classical
  let reached (p : ℕ) := ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ (r ∣ A ∨ r ∣ B) ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p
  by_contra absent
  let missing := P.filter (fun p => ¬ reached p)
  have hq' : q ∈ missing := Finset.mem_filter.mpr ⟨hq, absent⟩
  let s := missing.max' ⟨q, hq'⟩
  have hs := Finset.mem_filter.mp (missing.max'_mem ⟨q, hq'⟩)
  obtain ⟨prime, ne2, nez⟩ := hP s hs.1
  have hd : s ∣ A * B * ∏ p ∈ P, (p + 1) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hs.1) _
  rcases prime.dvd_mul.mp hd with h | h
  · exact hs.2 ⟨s, prime, ne2, nez, prime.dvd_mul.mp h, .refl⟩
  · obtain ⟨p, hp, edge⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp h
    obtain ⟨pprime, pne2, _⟩ := hP p hp
    have le := Nat.le_of_dvd (Nat.succ_pos p) edge
    have distinct : s ≠ p := by
      intro eq
      have hpdiv : p ∣ p + 1 := eq ▸ edge
      exact pprime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hpdiv)
    have hsp : s < p := by
      have := prime.eq_two_or_odd
      have := pprime.eq_two_or_odd
      omega
    have prev : reached p := by
      by_contra miss
      have mem : p ∈ missing := Finset.mem_filter.mpr ⟨hp, miss⟩
      exact (not_lt_of_ge (missing.le_max' p mem)) hsp
    obtain ⟨r, hr, r2, rz, root, path⟩ := prev
    exact hs.2 ⟨r, hr, r2, rz, root, path.tail ⟨prime, ne2, nez, edge⟩⟩

-- The size inequality.  If D is a family of simple primes each of which divides
-- (1 + z^e) * prod_(p in D) (p + 1), then the remaining primes and 2^a + 1 must carry enough
-- factors 2 and z to reach 2^a.
theorem dual_size {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (ha : 0 < a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (D : Finset ℕ) (hD : D ⊆ P)
    (hdiv : ∀ q ∈ D, q ∣ (1 + z ^ e) * ∏ p ∈ D, (p + 1)) :
    2 ^ a < 2 ^ (∑ q ∈ P \ D, (q + 1).factorization 2) *
      z ^ ((2 ^ a + 1).factorization z + ∑ q ∈ P \ D, (q + 1).factorization z) := by
  classical
  obtain ⟨Y0, hY0⟩ : ∏ q ∈ D, q ∣ (1 + z ^ e) * ∏ p ∈ D, (p + 1) :=
    Finset.prod_primes_dvd _ (fun q hq => (hP q (hD hq)).1.prime) hdiv
  have hNpos : 0 < ∏ q ∈ D, q := Finset.prod_pos fun q hq => (hP q (hD hq)).1.pos
  have hMpos : 0 < ∏ q ∈ P \ D, q :=
    Finset.prod_pos fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1.pos
  rw [← Finset.prod_sdiff hD, ← Finset.prod_sdiff hD] at balance
  have nonzero : ∏ p ∈ P \ D, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have first : ¬ 2 ∣ 2 ^ a + 1 := by
    have := dvd_pow_self 2 ha.ne'
    omega
  have f2 : ((2 ^ a + 1) * ∏ p ∈ P \ D, (p + 1)).factorization 2 =
      ∑ q ∈ P \ D, (q + 1).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd first, zero_add,
      Nat.factorization_prod_apply (g := fun p => p + 1) (fun p _ => Nat.succ_ne_zero p)]
  have fz : ((2 ^ a + 1) * ∏ p ∈ P \ D, (p + 1)).factorization z =
      (2 ^ a + 1).factorization z + ∑ q ∈ P \ D, (q + 1).factorization z := by
    rw [Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
      Nat.factorization_prod_apply (g := fun p => p + 1) (fun p _ => Nat.succ_ne_zero p)]
  have hMle : ∏ q ∈ P \ D, q ≤ ∏ p ∈ P \ D, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  generalize hX : (2 ^ a + 1) * ∏ p ∈ P \ D, (p + 1) = X at f2 fz
  generalize ∏ q ∈ P \ D, q = M at hMpos hMle balance
  generalize ∏ q ∈ D, q = N at hNpos hY0 balance
  have hXne : X ≠ 0 := by
    rw [← hX]
    exact mul_ne_zero (by positivity) nonzero
  have hXdvd : X ∣ 2 ^ (a + 1) * z ^ e * M := by
    refine ⟨Y0, Nat.eq_of_mul_eq_mul_right hNpos ?_⟩
    calc 2 ^ (a + 1) * z ^ e * M * N = 2 ^ (a + 1) * z ^ e * (M * N) := by ring
      _ = (2 ^ a + 1) * (1 + z ^ e) * ((∏ p ∈ P \ D, (p + 1)) * ∏ p ∈ D, (p + 1)) := balance.symm
      _ = (2 ^ a + 1) * (∏ p ∈ P \ D, (p + 1)) * ((1 + z ^ e) * ∏ p ∈ D, (p + 1)) := by ring
      _ = X * Y0 * N := by rw [hY0, hX]; ring
  obtain ⟨i, X1, h2X1, hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hXne 2 (by norm_num)
  have hX1ne : X1 ≠ 0 := by
    rintro rfl
    simp at hi
    exact hXne hi
  obtain ⟨j, m, hzm, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hX1ne z hz.ne_one
  have hmX1 : m ∣ X1 := ⟨z ^ j, by rw [hj]; ring⟩
  have hX1X : X1 ∣ X := ⟨2 ^ i, by rw [hi]; ring⟩
  have cop2 : Nat.Coprime m 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h => h2X1 (h.trans hmX1)).symm
  have copz : Nat.Coprime m z := ((Nat.Prime.coprime_iff_not_dvd hz).mpr hzm).symm
  have cop : Nat.Coprime m (2 ^ (a + 1) * z ^ e) :=
    Nat.Coprime.mul_right (cop2.pow_right _) (copz.pow_right _)
  have hmM : m ≤ M :=
    Nat.le_of_dvd hMpos (cop.dvd_of_dvd_mul_left ((hmX1.trans hX1X).trans hXdvd))
  have hi' : i ≤ ∑ q ∈ P \ D, (q + 1).factorization 2 := by
    rw [← f2]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hXne).mp ⟨X1, hi⟩
  have hj' : j ≤ (2 ^ a + 1).factorization z + ∑ q ∈ P \ D, (q + 1).factorization z := by
    rw [← fz]
    exact (hz.pow_dvd_iff_le_factorization hXne).mp ((Dvd.intro _ hj.symm).trans hX1X)
  generalize ∑ q ∈ P \ D, (q + 1).factorization 2 = s' at hi' ⊢
  generalize (2 ^ a + 1).factorization z + ∑ q ∈ P \ D, (q + 1).factorization z = u at hj' ⊢
  have upper : X ≤ 2 ^ s' * z ^ u * M := by
    rw [hi, hj, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hi')
      (Nat.pow_le_pow_right hz.pos hj')) hmM
  have lower : 2 ^ a * M < X := by
    rw [← hX]
    calc 2 ^ a * M < (2 ^ a + 1) * M := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hMpos
      _ ≤ _ := Nat.mul_le_mul_left _ hMle
  exact Nat.lt_of_mul_lt_mul_right (lower.trans_le upper)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1.H1 := by
  classical
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨B1 + 5 * B2, ?_⟩
  intro n perfect repeated he ha h5 hq h43 h61
  have hn : n ≠ 0 := perfect.2.ne'
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by norm_num : 2 ≠ 0)).trans ((repeated 17).mpr rfl).2.2
  have h17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, hn⟩
  have simple (p) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 17) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      hz ((repeated p).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect h17 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hz : Nat.Prime 17 := by norm_num
  have ha' : 0 < padicValNat 2 n := by omega
  generalize hPdef : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) = P
    at primes balance
  have hPsub : P ⊆ n.primeFactors := by
    rw [← hPdef]
    exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hP3 (p) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 17 := by
    obtain ⟨prime, ne2⟩ := primes p hp
    rw [← hPdef] at hp
    exact ⟨prime, ne2, by simpa using (Finset.mem_filter.mp hp).2⟩
  let reach (q : ℕ) := ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 1 + 17 ^ n.factorization 17 ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r q
  let D := P.filter reach
  have hDP : D ⊆ P := Finset.filter_subset _ _
  have hdiv : ∀ q ∈ D, q ∣ (1 + 17 ^ n.factorization 17) * ∏ p ∈ D, (p + 1) := by
    intro q hq
    obtain ⟨r, pr, r2, rz, root, path⟩ := (Finset.mem_filter.mp hq).2
    rcases Relation.ReflTransGen.cases_tail path with rfl | ⟨c, pc, edge⟩
    · exact dvd_mul_of_dvd_left root _
    · have hc : c ∈ D := Finset.mem_filter.mpr
        ⟨reach_mem hz primes balance pr r2 rz root pc, r, pr, r2, rz, root, pc⟩
      exact dvd_mul_of_dvd_right
        (edge.2.2.2.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) hc)) _
  have key := dual_size hz ha' primes balance D hDP hdiv
  have hTsub : P \ D ⊆ n.primeFactors := Finset.sdiff_subset.trans hPsub
  have hsrc : ∀ q ∈ P \ D, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r q := by
    intro q hq
    obtain ⟨hqP, hqD⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨r, pr, r2, rz, hr | hr, path⟩ := source_cover hP3 balance q hqP
    · exact ⟨r, pr, r2, rz, hr, path⟩
    · exact (hqD (Finset.mem_filter.mpr ⟨hqP, r, pr, r2, rz, hr, path⟩)).elim
  have b1 := h1 n perfect repeated he ha h5 hq h43 h61 (P \ D) hTsub hsrc
  have b2 := h2 n perfect repeated he ha h5 hq h43 h61 (P \ D) hTsub hsrc
  have chain : 2 ^ padicValNat 2 n < 2 ^ (B1 + 5 * B2) :=
    calc 2 ^ padicValNat 2 n
        < 2 ^ (∑ q ∈ P \ D, (q + 1).factorization 2) *
          17 ^ ((2 ^ padicValNat 2 n + 1).factorization 17 +
            ∑ q ∈ P \ D, (q + 1).factorization 17) := key
      _ ≤ 2 ^ B1 * 17 ^ B2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) b1)
          (Nat.pow_le_pow_right (by norm_num) b2)
      _ ≤ 2 ^ B1 * 32 ^ B2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (B1 + 5 * B2) := by rw [pow_add, pow_mul]; norm_num
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp chain).le

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1
