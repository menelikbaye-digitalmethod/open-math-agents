import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.GCD.Basic

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R2

/-- Only the first two binary Mersenne numbers divide a positive binary power plus one. -/
theorem mersenne_divisor_gap {d a : ℕ} (hd : 0 < d) (h : 2 ^ d - 1 ∣ 2 ^ a + 1) :
    d = 1 ∨ d = 2 := by
  by_contra! hc
  have hd3 : 3 ≤ d := by omega
  have rem := Nat.mod_lt a hd
  have hr : 1 ≤ 2 ^ (a % d) := Nat.one_le_pow _ 2 (by decide)
  have ha : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)
  have hm : (2 ^ (a % d) + 1) % (2 ^ d - 1) = 0 := calc
    _ = ((2 ^ (a % d) - 1) + 2) % (2 ^ d - 1) := by congr 1; omega
    _ = (((2 ^ a - 1) % (2 ^ d - 1)) + 2) % (2 ^ d - 1) := by
      rw [Nat.pow_sub_one_mod_pow_sub_one]
    _ = (2 ^ a - 1 + 2) % (2 ^ d - 1) := Nat.mod_add_mod _ _ _
    _ = (2 ^ a + 1) % (2 ^ d - 1) := by congr 1; omega
    _ = 0 := Nat.mod_eq_zero_of_dvd h
  have hle := Nat.le_of_dvd (by positivity : 0 < 2 ^ (a % d) + 1) (Nat.dvd_of_mod_eq_zero hm)
  have hp : 2 ^ (a % d) ≤ 2 ^ (d - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have four : 2 ^ 2 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by
    calc 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) (by omega)
         _ = _ := pow_succ _ _
  norm_num at four
  omega

/-- The common factors of two balanced supports cancel. The larger binary seed
determines both the added prime and the change of exponent. -/
theorem single_extension {s d p q j k : ℕ} {U : Finset ℕ} (hk : k ≤ s + 1) (fresh : p ∉ U)
    (small : (2 ^ s + 1) * (∏ r ∈ U, (1 + r)) = 2 ^ (s + 1 - k) * q ^ j * ∏ r ∈ U, r)
    (large : (2 ^ (s + d) + 1) * (∏ r ∈ insert p U, (1 + r)) =
      2 ^ (s + d + 1 - k) * q ^ j * ∏ r ∈ insert p U, r) :
    (d = 1 ∧ p = 2 ^ (s + d) + 1) ∨ (d = 2 ∧ 3 * p = 2 ^ (s + d) + 1) := by
  classical
  rw [Finset.prod_insert fresh, Finset.prod_insert fresh,
    show s + d + 1 - k = (s + 1 - k) + d by omega, pow_add 2 (s + 1 - k)] at large
  let A := ∏ r ∈ U, (1 + r)
  have hA : 0 < A := Finset.prod_pos (fun _ _ => by omega)
  have eq : ((2 ^ (s + d) + 1) * (1 + p)) * A = (2 ^ d * p * (2 ^ s + 1)) * A := calc
    _ = 2 ^ (s + 1 - k) * 2 ^ d * q ^ j * (p * ∏ r ∈ U, r) := by simpa [A, mul_assoc] using large
    _ = (2 ^ d * p) * (2 ^ (s + 1 - k) * q ^ j * ∏ r ∈ U, r) := by ring
    _ = _ := by rw [← small]; simp only [A, mul_assoc]
  have cancel := Nat.eq_of_mul_eq_mul_right hA eq
  rw [pow_add] at cancel
  have key : (2 ^ d - 1) * p = 2 ^ (s + d) + 1 := by
    have aux : 2 ^ d * p = 2 ^ (s + d) + 1 + p := by
      rw [pow_add]; nlinarith only [cancel]
    rw [Nat.sub_mul, one_mul, aux, Nat.add_sub_cancel]
  have hd : 0 < d := by
    by_contra! z
    have : d = 0 := by omega
    simp [this] at key
  rcases mersenne_divisor_gap hd ⟨p, key.symm⟩ with h | h
  · left; exact ⟨h, by simpa only [h, pow_one, Nat.reduceSub, one_mul] using key⟩
  · right; exact ⟨h, by subst d; exact key⟩

private theorem erase_seed {s d k q j p : ℕ} {T : Finset ℕ} (hk : k ≤ s + 1)
    (hp : p ∈ T) (pp : 0 < p) (seed : (2 ^ d - 1) * p = 2 ^ (s + d) + 1)
    (balance : (2 ^ (s + d) + 1) * (∏ r ∈ T, (1 + r)) =
      2 ^ (s + d + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    (2 ^ s + 1) * (∏ r ∈ T.erase p, (1 + r)) = 2 ^ (s + 1 - k) * q ^ j * ∏ r ∈ T.erase p, r := by
  classical
  have hp2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ 2 (by decide)
  have add : 2 ^ d * p = 2 ^ (s + d) + 1 + p := by
    rw [Nat.sub_mul, one_mul] at seed
    have h := Nat.mul_le_mul_right p hp2
    simp only [one_mul] at h
    rw [← seed, Nat.sub_add_cancel h]
  have swap : (2 ^ (s + d) + 1) * (1 + p) = (2 ^ d * p) * (2 ^ s + 1) := by
    rw [pow_add] at add ⊢
    nlinarith only [add]
  rw [← Finset.mul_prod_erase T (fun r : ℕ => 1 + r) hp,
    ← Finset.mul_prod_erase T (fun r : ℕ => r) hp,
    show s + d + 1 - k = (s + 1 - k) + d by omega, pow_add 2 (s + 1 - k)] at balance
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < 2 ^ d) pp)
  calc
    _ = ((2 ^ d * p) * (2 ^ s + 1)) * ∏ r ∈ T.erase p, (1 + r) := by ring
    _ = (2 ^ (s + d) + 1) * ((1 + p) * ∏ r ∈ T.erase p, (1 + r)) := by rw [← swap, mul_assoc]
    _ = _ := balance.trans (by ring)

private theorem supported_prime {q j e p : ℕ} {T : Finset ℕ} (hq : q.Prime) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (pr : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (h : p ∣ 2 ^ e * q ^ j * ∏ r ∈ T, r) : p ∈ T := by
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact False.elim (hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm)
    · exact False.elim (hpq ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm)
  · obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp h
    exact ((pr r hr).1.dvd_iff_eq hp.ne_one |>.mp hpr) ▸ hr


private theorem seed_charge {s d p : ℕ} (hs : 0 < s) (hd : 0 < d)
    (seed : (2 ^ d - 1) * p = 2 ^ (s + d) + 1) : (p + 1).factorization 2 = d := by
  have hd0 : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne'
  have hs0 : 2 ∣ 2 ^ s := dvd_pow_self 2 hs.ne'
  have hd1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ 2 (by decide)
  have hm : ¬ 2 ∣ 2 ^ d - 1 := by omega
  have ho : ¬ 2 ∣ 2 ^ s + 1 := by omega
  have ep : (2 ^ d - 1) * (p + 1) = 2 ^ d * (2 ^ s + 1) := by
    rw [Nat.mul_add, mul_one, seed, pow_add, Nat.mul_add, mul_one, mul_comm (2 ^ s)]
    omega
  have ev := congrArg (fun x : ℕ => x.factorization 2) ep
  rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul (by positivity) (by omega),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hm,
    Nat.factorization_eq_zero_of_not_dvd ho, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same, add_zero, zero_add] at ev
  exact ev

private theorem composite_factors {n : ℕ} (large : 1 < n) (composite : ¬n.Prime) :
    ∃ u v : ℕ, u.Prime ∧ u ≤ v ∧ n = u * v := by
  exact ⟨n.minFac, n / n.minFac, Nat.minFac_prime (by omega),
    Nat.minFac_le_div (by omega) composite, (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm⟩


private theorem source_or_parent {q j k a p : ℕ} {T : Finset ℕ} (pr : p.Prime) (hp : p ∈ T)
    (balance : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    p ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, p ∣ r + 1 := by
  have h : p ∣ (2 ^ a + 1) * ∏ r ∈ T, (1 + r) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp) _
  rcases pr.dvd_mul.mp h with seed | other
  · exact Or.inl seed
  · obtain ⟨r, hr, hd⟩ := (pr.prime.dvd_finsetProd_iff (fun x : ℕ => 1 + x)).mp other
    exact Or.inr ⟨r, hr, by rwa [add_comm]⟩

private theorem parent_size {u v : ℕ} (hu : u.Prime) (hu2 : u ≠ 2) (hv : v.Prime)
    (hv2 : v ≠ 2) (edge : u ∣ v + 1) : u < v ∧ 2 * (u - 1) ≤ v - 1 := by
  obtain ⟨m, hm⟩ := edge
  have u3 := hu.two_le
  have ou := Nat.odd_iff.mp (hu.odd_of_ne_two hu2)
  have ov := Nat.odd_iff.mp (hv.odd_of_ne_two hv2)
  have m2 : 2 ≤ m := by
    by_contra! h
    rcases (show m = 0 ∨ m = 1 by omega) with e | e
    · simp [e] at hm
    · simp [e] at hm; omega
  have := Nat.mul_le_mul_left u m2
  omega

/-- Starting with the seed primes, repeatedly adjoin the odd prime factors of their
successors, excluding the fixed prime. After at most a rounds this is the entire support. -/
theorem reconstruct_support {q j k a : ℕ} {T : Finset ℕ} (hq : q.Prime)
    (pr : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (balance : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    let f := fun n : ℕ => (n.primeFactors.erase 2).erase q
    let next := fun S : Finset ℕ => S ∪ S.biUnion (fun r => f (r + 1))
    T = next^[a] (f (2 ^ a + 1)) := by
  classical
  intro f next
  let R := fun n : ℕ => next^[n] (f (2 ^ a + 1))
  change T = R a
  have step (n : ℕ) : R (n + 1) = R n ∪ (R n).biUnion (fun r => f (r + 1)) :=
    Function.iterate_succ_apply' next n _
  have mem {n p : ℕ} (hn : n ≠ 0) :
      p ∈ f n ↔ p ≠ q ∧ p ≠ 2 ∧ p.Prime ∧ p ∣ n := by
    simp [f, Finset.mem_erase, Nat.mem_primeFactors, hn]
  have seed : f (2 ^ a + 1) ⊆ T := by
    intro p hp
    obtain ⟨pq, p2, pp, hit⟩ := (mem (by positivity)).mp hp
    apply supported_prime hq pp p2 pq pr
    rw [← balance]
    exact dvd_mul_of_dvd_left hit _
  have closed : ∀ r ∈ T, f (r + 1) ⊆ T := by
    intro r hr p hp
    obtain ⟨pq, p2, pp, hit⟩ := (mem (by omega)).mp hp
    apply supported_prime hq pp p2 pq pr
    rw [← balance]
    have hd : p ∣ 1 + r := by rwa [add_comm]
    exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x) hr)) _
  have bracket (n : ℕ) : f (2 ^ a + 1) ⊆ R n ∧ R n ⊆ T := by
    induction n with
    | zero => exact ⟨Finset.Subset.rfl, seed⟩
    | succ n ih =>
      rw [step]
      refine ⟨ih.1.trans Finset.subset_union_left, ?_⟩
      intro p hp
      rcases Finset.mem_union.mp hp with keep | new
      · exact ih.2 keep
      · obtain ⟨r, hr, hit⟩ := Finset.mem_biUnion.mp new
        exact closed r (ih.2 hr) hit
  have bound : ∀ p ∈ T, p ≤ 2 ^ a + 1 := by
    intro p hp
    let M := T.max' ⟨p, hp⟩
    have hM : M ∈ T := Finset.max'_mem _ _
    apply (Finset.le_max' T p hp).trans
    rcases source_or_parent (pr M hM).1 hM balance with root | ⟨r, hr, edge⟩
    · exact Nat.le_of_dvd (by positivity) root
    · have up := (parent_size (pr M hM).1 (pr M hM).2.1 (pr r hr).1 (pr r hr).2.1 edge).1
      exact False.elim ((not_lt_of_ge (Finset.le_max' T r hr)) up)
  have missing (n : ℕ) : ∀ p ∈ T, p ∉ R n → 2 ^ n * (p - 1) ≤ 2 ^ a := by
    induction n with
    | zero =>
      intro p hp _
      have h := bound p hp
      simpa only [pow_zero, one_mul, Nat.add_sub_cancel] using Nat.sub_le_sub_right h 1
    | succ n ih =>
      intro p hp outside
      obtain ⟨pp, p2, pq⟩ := pr p hp
      rcases source_or_parent pp hp balance with h | ⟨r, hr, h⟩
      · exact False.elim (outside ((bracket (n + 1)).1 ((mem (by positivity)).mpr ⟨pq, p2, pp, h⟩)))
      · have rmiss : r ∉ R n := by
          intro hin
          apply outside
          rw [step]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hin, (mem (by omega)).mpr ⟨pq,p2,pp,h⟩⟩)
        have shrink := (parent_size pp p2 (pr r hr).1 (pr r hr).2.1 h).2
        have hle := (Nat.mul_le_mul_left (2 ^ n) shrink).trans (ih r hr rmiss)
        simpa only [pow_succ, Nat.mul_assoc] using hle
  apply Finset.Subset.antisymm _ (bracket a).2
  intro p hp
  by_contra no
  have h := missing a p hp no
  have hp' := (pr p hp).1.two_le
  have ne := (pr p hp).2.1
  have g := Nat.mul_lt_mul_of_pos_left (show 1 < p - 1 by omega) (show 0 < 2 ^ a by positivity)
  simp only [mul_one] at g
  omega


private theorem extract_seed {q j k a w d : ℕ} {T : Finset ℕ} (hq : q.Prime)
    (large : max 5 k + 2 ≤ a) (off : 3 * q < 2 ^ a + 1)
    (pr : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r)
    (jump : d = 1 ∨ d = 2) (pw : w.Prime) (form : (2 ^ d - 1) * w = 2 ^ a + 1) :
    w ∈ T ∧ max 5 k ≤ a - d ∧ a - d < a ∧ (w + 1).factorization 2 = d ∧
      (2 ^ (a - d) + 1) * (∏ r ∈ T.erase w, (1 + r)) =
      2 ^ (a - d + 1 - k) * q ^ j * ∏ r ∈ T.erase w, r := by
  let b := a - d
  have hb : max 5 k ≤ b := by dsimp [b]; omega
  have ab : b + d = a := by dsimp [b]; omega
  have qw : q < w := by
    rcases jump with e | e <;> norm_num [e] at form <;> omega
  have q2 := hq.two_le
  have hw : w ∈ T := by
    apply supported_prime hq pw (by omega) (by omega) pr
    rw [← bal]
    exact dvd_mul_of_dvd_left (show w ∣ 2 ^ a + 1 from ⟨_, form.symm.trans (Nat.mul_comm _ _)⟩) _
  have fs : (2 ^ d - 1) * w = 2 ^ (b + d) + 1 := by rwa [ab]
  exact ⟨hw, hb, by omega, seed_charge (show 0 < b by omega) (by omega) fs,
    erase_seed (s := b) (d := d) (q := q) (j := j) (k := k) (show k ≤ b + 1 by omega) hw pw.pos fs (by simpa only [ab] using bal)⟩

/-- Outside the finite initial range, an exact solution admits a balanced deletion
of one prime precisely for a prime seed or three times a prime. -/
theorem predecessor_iff {q j k a : ℕ} {T : Finset ℕ} (hq : q.Prime)
    (large : max 5 k + 2 ≤ a) (off : 3 * q < 2 ^ a + 1)
    (pr : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    (∃ w ∈ T, ∃ b : ℕ, max 5 k ≤ b ∧ b < a ∧
      (2 ^ b + 1) * (∏ r ∈ T.erase w, (1 + r)) =
        2 ^ (b + 1 - k) * q ^ j * ∏ r ∈ T.erase w, r) ↔
    (2 ^ a + 1).Prime ∨ ∃ w : ℕ, w.Prime ∧ 3 * w = 2 ^ a + 1 := by
  constructor
  · rintro ⟨w, hw, b, hb, lt, old⟩
    have add : b + (a - b) = a := by omega
    have inserted := single_extension (d := a - b) (p := w) (by omega : k ≤ b + 1)
      (Finset.notMem_erase _ _) old (by simpa only [add, Finset.insert_erase hw] using bal)
    rw [add] at inserted
    rcases inserted with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (h ▸ (pr w hw).1)
    · exact Or.inr ⟨w, (pr w hw).1, h⟩
  · intro source
    have peel {d w : ℕ} (jump : d = 1 ∨ d = 2) (pw : w.Prime) (form : (2 ^ d - 1) * w = 2 ^ a + 1) :
        ∃ w ∈ T, ∃ b : ℕ, max 5 k ≤ b ∧ b < a ∧
          (2 ^ b + 1) * (∏ r ∈ T.erase w, (1 + r)) =
            2 ^ (b + 1 - k) * q ^ j * ∏ r ∈ T.erase w, r := by
      obtain ⟨hw, hb, dec, _, old⟩ := extract_seed hq large off pr bal jump pw form
      exact ⟨w, hw, a - d, hb, dec, old⟩
    rcases source with pf | ⟨w, pw, hw⟩
    · exact peel (d := 1) (Or.inl rfl) pf (by norm_num)
    · exact peel (d := 2) (Or.inr rfl) pw (by change 3 * w = _; exact hw)


/-- Even exponents with a composite binary seed, on its computed prime support. -/
def H1 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ J : ℕ, ∀ a u v : ℕ, max 5 k + 2 ≤ a → 3 * q < 2 ^ a + 1 →
      Even a → u.Prime → u ≤ v → 2 ^ a + 1 = u * v →
      let f := fun n : ℕ => (n.primeFactors.erase 2).erase q
      let next := fun S : Finset ℕ => S ∪ S.biUnion (fun r => f (r + 1))
      let T := next^[a] (f (2 ^ a + 1))
      (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r →
      ∀ p ∈ T, ordCompl[2] (p + 1) ≠ 1 → (p + 1).factorization 2 ≤ J

/-- Odd exponents with a composite quotient after removing a factor of three. -/
def H2 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ J : ℕ, ∀ a u v : ℕ, max 5 k + 2 ≤ a → 3 * q < 2 ^ a + 1 →
      Odd a → u.Prime → u ≤ v → 2 ^ a + 1 = 3 * (u * v) →
      let f := fun n : ℕ => (n.primeFactors.erase 2).erase q
      let next := fun S : Finset ℕ => S ∪ S.biUnion (fun r => f (r + 1))
      let T := next^[a] (f (2 ^ a + 1))
      (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r →
      ∀ p ∈ T, ordCompl[2] (p + 1) ≠ 1 → (p + 1).factorization 2 ≤ J


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro evenCase oddCase q j k hq hq2 hj lo hi ne
  obtain ⟨E, ev⟩ := evenCase q j k hq hq2 hj lo hi ne
  obtain ⟨O, od⟩ := oddCase q j k hq hq2 hj lo hi ne
  let J := max (max E O) (max 5 k + 3 * q + 3)
  refine ⟨J, ?_⟩
  suffices all : ∀ a : ℕ, ∀ T : Finset ℕ, max 5 k ≤ a →
      (∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q) →
      (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r →
      ∑ r ∈ T, (r + 1).factorization 2 = a + 1 - k →
      ∀ p ∈ T, ordCompl[2] (p + 1) ≠ 1 → (p + 1).factorization 2 ≤ J by
    intro a T ha pr bal sum _
    exact all a T ha pr bal sum
  intro a
  induction a using Nat.strong_induction_on with
  | h a prev =>
    intro T ha pr bal sum p hp marked
    have cap : (p + 1).factorization 2 ≤ a + 1 - k := by
      rw [← sum]
      exact Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization 2) (fun _ _ => Nat.zero_le _) hp
    by_cases small : a < max 5 k + 2
    · dsimp [J]; omega
    by_cases core : 2 ^ a + 1 ≤ 3 * q
    · have hpow : a < 2 ^ a := Nat.lt_two_pow_self
      dsimp [J]; omega
    have peel (d w : ℕ) (jump : d = 1 ∨ d = 2) (pw : w.Prime)
        (form : (2 ^ d - 1) * w = 2 ^ a + 1) : (p + 1).factorization 2 ≤ J := by
      obtain ⟨hw, hb, dec, charge, old⟩ := extract_seed hq (by omega) (by omega) pr bal jump pw form
      by_cases same : p = w
      · subst p; dsimp [J]; omega
      have total : ∑ r ∈ T.erase w, (r + 1).factorization 2 = a - d + 1 - k := by
        have h := Finset.add_sum_erase T (fun r : ℕ => (r + 1).factorization 2) hw
        rw [charge, sum] at h
        omega
      exact prev (a - d) dec (T.erase w) hb (fun r hr => pr r (Finset.mem_of_mem_erase hr))
        old total p (Finset.mem_erase.mpr ⟨same, hp⟩) marked
    have canonical := reconstruct_support hq pr bal
    rcases Nat.even_or_odd a with ea | oa
    · by_cases prime : (2 ^ a + 1).Prime
      · exact peel 1 _ (Or.inl rfl) prime (by norm_num)
      · obtain ⟨u, v, pu, ordered, form⟩ := composite_factors (Nat.succ_lt_succ (by positivity) : 1 < 2 ^ a + 1) prime
        have h := ev a u v (by omega) (by omega) ea pu ordered form
        dsimp only at canonical h
        rw [← canonical] at h
        exact (h bal p hp marked).trans (by dsimp [J]; omega)
    · have three : 3 ∣ 2 ^ a + 1 := by simpa using oa.nat_add_dvd_pow_add_pow 2 1
      obtain ⟨t, ht⟩ := three
      by_cases prime : t.Prime
      · exact peel 2 t (Or.inr rfl) prime (by change 3 * t = _; exact ht.symm)
      · have big : 1 < t := by have h := hq.two_le; omega
        obtain ⟨u, v, pu, ordered, form⟩ := composite_factors big prime
        have h := od a u v (by omega) (by omega) oa pu ordered (ht.trans (congrArg (3 * ·) form))
        dsimp only at canonical h
        rw [← canonical] at h
        exact (h bal p hp marked).trans (by dsimp [J]; omega)


private theorem evidence {q j k a : ℕ} {T : Finset ℕ} (ha : 0 < a) (hq : q.Prime) (hq2 : q ≠ 2)
    (pr : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    (∑ r ∈ T, (r + 1).factorization 2 = a + 1 - k) ∧
    (∀ r ∈ T, ordCompl[2] (r + 1) ≠ 1 → q ∣ r + 1 ∨ ∃ t ∈ T, t ∣ r + 1) := by
  constructor
  · have o : Odd (q ^ j * ∏ r ∈ T, r) := (show Odd (q ^ j) from (hq.odd_of_ne_two hq2).pow).mul
      (Finset.prod_induction (fun r : ℕ => r) Odd (fun _ _ hx hy => hx.mul hy)
        (by decide) (fun r hr => (pr r hr).1.odd_of_ne_two (pr r hr).2.1))
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    have seed : ¬ 2 ∣ 2 ^ a + 1 := by omega
    have core : ¬ 2 ∣ q ^ j * ∏ r ∈ T, r := by obtain ⟨t, ht⟩ := o; omega
    have nz : ∏ r ∈ T, (1 + r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    rw [Nat.mul_assoc (2 ^ (a + 1 - k))] at bal
    have val := congrArg (fun n : ℕ => n.factorization 2) bal
    rw [Nat.factorization_mul (by positivity) nz, Nat.factorization_mul (by positivity) o.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd seed,
      Nat.factorization_eq_zero_of_not_dvd core, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      zero_add, add_zero, Nat.factorization_prod (fun r _ => by omega), Finsupp.finsetSum_apply] at val
    simpa only [add_comm 1] using val
  · intro r hr nontriv
    obtain ⟨p, pp, h⟩ := Nat.exists_prime_and_dvd nontriv
    have p2 : p ≠ 2 := fun e => Nat.not_dvd_ordCompl Nat.prime_two (by omega : r + 1 ≠ 0) (e ▸ h)
    have hit := h.trans (Nat.ordCompl_dvd (r + 1) 2)
    by_cases eq : p = q
    · exact Or.inl (eq ▸ hit)
    right
    refine ⟨p, supported_prime (j := j) (e := a + 1 - k) hq pp p2 eq pr ?_, hit⟩
    rw [← bal]
    have edge : p ∣ 1 + r := by rwa [add_comm]
    exact dvd_mul_of_dvd_right (edge.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x) hr)) _

private theorem evaluate_support (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2) {q j k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hj : 1 ≤ j) (lo : q ^ j < 2 ^ k) (hi : 2 ^ k < 2 * q ^ j)
    (ne : 2 ^ k * q ≠ q ^ j * (q + 1)) :
    ∃ J : ℕ, ∀ a : ℕ, max 5 k ≤ a →
      let f := fun n : ℕ => (n.primeFactors.erase 2).erase q
      let next := fun S : Finset ℕ => S ∪ S.biUnion (fun r => f (r + 1))
      let T := next^[a] (f (2 ^ a + 1))
      (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r →
      ∀ p ∈ T, ordCompl[2] (p + 1) ≠ 1 → (p + 1).factorization 2 ≤ J := by
  obtain ⟨J, bound⟩ := h q j k hq hq2 hj lo hi ne
  refine ⟨J, ?_⟩
  intro a ha f next T bal
  have good {n p : ℕ} (hp : p ∈ f n) : p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
    obtain ⟨pq, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨p2, hp⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, p2, pq⟩
  have valid (i : ℕ) : ∀ r ∈ next^[i] (f (2 ^ a + 1)), r.Prime ∧ r ≠ 2 ∧ r ≠ q := by
    induction i with
    | zero => exact fun _ hr => good hr
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      rcases Finset.mem_union.mp hr with hin | hnew
      · exact ih r hin
      · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hnew
        exact good hs
  obtain ⟨sum, closed⟩ := evidence (by omega) hq hq2 (valid a) bal
  exact bound a T ha (valid a) bal sum closed

/-- The two computed residual families are also necessary for the original bound. -/
theorem parent_iff : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor <;>
      intro q j k hq hq2 hj lo hi ne <;>
      obtain ⟨J, bound⟩ := evaluate_support h hq hq2 hj lo hi ne <;>
      exact ⟨J, fun a _ _ ha _ _ _ _ _ => bound a (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2


end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R2
