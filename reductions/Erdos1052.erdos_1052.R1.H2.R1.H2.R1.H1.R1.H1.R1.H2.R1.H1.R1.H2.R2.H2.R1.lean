import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2

/-!
The unique simple prime in the window must be one less than twice or four
times a repeated prime z. In the first case there are at most 117 repeated
odd primes, in the second at most 57. When the exponent of 2 is 16 modulo
32, the additional repeated prime 65537 forces z to be at least 40422
and excludes the second case. For each remaining pair it suffices to
bound the number of simple prime divisors at least 126943. Finiteness at
fixed total prime count then bounds the exponent of 2.
-/
-- Credit: @overhex

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1


theorem direct_pair {q z : ℕ} {extra : ℕ → Prop}
    (hq : q < 126943) (hz : 25000 ≤ z)
    (unique : ∀ r, extra r ∧ r < 126943 → r = q)
    (shape : (q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
      (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1))) :
    (q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) := by
  rcases shape with h | h | ⟨he, _, hx⟩
  · exact Or.inl h
  · exact Or.inr h
  · have := unique (2*z-1) ⟨hx, by omega⟩
    omega

theorem kernel_size {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (hg : ∀ x ∈ S, S.card + 3 ≤ x)
    (budget : ∏ x ∈ S, (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    2101 * S.card + 6299 ≤ 4*z := by
  let f := fun x : ℕ => (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ)))
  have pos (x : ℕ) (h : x ∈ S) : 0 < (x:ℚ)-2-(S.card:ℚ) := by
    have hb : (S.card:ℚ) + 3 ≤ x := by exact_mod_cast hg x h
    linarith
  have one (x : ℕ) (h : x ∈ S) : 1 ≤ f x := by
    apply (le_div_iff₀ (pos x h)).mpr
    have hcard : (0:ℚ) ≤ S.card := by positivity
    linarith
  have hle : f z ≤ ∏ x ∈ S, f x := by
    simpa using (Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hz)
      (fun x (h : x ∈ ({z}:Finset ℕ)) => (one x ((Finset.singleton_subset_iff.mpr hz) h)).trans' zero_le_one)
      (fun x hx _ => one x hx) : (∏ x ∈ ({z}:Finset ℕ), f x) ≤ ∏ x ∈ S, f x)
  have h := (div_le_iff₀ (pos z hz)).mp (hle.trans budget)
  have h' : (2101:ℚ) * S.card + 6299 ≤ 4*z := by linarith
  exact_mod_cast h'

theorem exceptional_pair_cost {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (hpos : 0 < z) (hsmall : z ≤ 40421) (hw : 65537 ∈ S)
    (budget : ∏ x ∈ S, (1 + 5 / (x:ℚ)) ≤ 5001/5000) : False := by
  have hne : z ≠ 65537 := by omega
  have sub : ({z,65537}:Finset ℕ) ⊆ S := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hw)
  have hle := Finset.prod_le_prod_of_subset_of_one_le (f := fun x : ℕ => 1 + 5 / (x:ℚ)) sub
    (fun x _ => by positivity) (fun x _ _ => le_add_of_nonneg_right (by positivity))
  have hh := hle.trans budget
  simp [hne] at hh
  have hz' : (0:ℚ) < z := by exact_mod_cast hpos
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) hz' (by exact_mod_cast hsmall : (z:ℚ) ≤ 40421)
  linarith

theorem fermat_divisor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 32 = 16) : 65537 ∣ n := by
  let m := padicValNat 2 n
  have he : m = 16 * (2 * (m / 32) + 1) := by dsimp [m] at *; omega
  have hodd : Odd (2 * (m / 32) + 1) := ⟨_, rfl⟩
  have hd : 65537 ∣ 2 ^ m + 1 := by
    have h := hodd.nat_add_dvd_pow_add_pow (2^16 : ℕ) 1
    simpa only [one_pow, ← pow_mul, ← he, (by decide : (2:ℕ)^16 + 1 = 65537)] using h
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (p := 2) (n := n) (by omega)
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hs := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) mem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hs
  rw [Nat.factorization_def _ Nat.prime_two, Nat.add_comm] at hs
  have hp : Nat.Prime 65537 := by norm_num
  exact (hp.dvd_mul.mp (hd.trans hs)).resolve_left (by decide)

theorem low_residue_shape {n q z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 32 = 16)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : z ∈ S) (hzlo : 25000 ≤ z) (hq : q < 126943)
    (unique : ∀ r, ((19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) ∧ r < 126943) → r = q)
    (shape : (q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
      (q+3 = 4*z ∧ z%3 = 1 ∧ (19423 < 2*z-1 ∧ (2*z-1).Prime ∧ (2*z-1) ∣ n ∧ ¬ (2*z-1)^2 ∣ n)))
    (budget : ∏ x ∈ S, (1 + 5 / (x:ℚ)) ≤ 5001/5000) :
    40422 ≤ z ∧ q+1 = 2*z ∧ z%3 = 1 := by
  have shapes := direct_pair hq hzlo unique shape
  have hw : 65537 ∈ S := by
    apply (hS _).mpr
    refine ⟨by norm_num, by decide, ?_⟩
    by_contra hns
    have heq := unique 65537 ⟨⟨by decide, by norm_num, fermat_divisor hn hm, hns⟩, by decide⟩
    rcases shapes with h|h <;> omega
  have hzbig : 40422 ≤ z := by
    by_contra! hb
    exact exceptional_pair_cost hz (by omega) (by omega) hw budget
  exact ⟨hzbig, shapes.resolve_right (by rintro ⟨he, _⟩; omega)⟩


/-- Finiteness with a fixed number of distinct prime divisors converts a
bound on the number of large simple primes into an exponent bound. -/
private theorem bound_from_tail (K : ℕ) : ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → S.card ≤ 117 →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p^2 ∣ n)).card ≤ K →
    padicValNat 2 n ≤ A := by
  classical
  have finite := (Set.finite_Iic (126943 + 117 + K)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn S hS hs ht
  let T := n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p^2 ∣ n)
  have sub : n.primeFactors ⊆ (Finset.range 126943 ∪ S) ∪ T := by
    intro p hp
    by_cases small : p < 126943
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr small))
    by_cases sq : p^2 ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        ((hS p).mpr ⟨Nat.prime_of_mem_primeFactors hp, by omega, sq⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, sq⟩)
  have c := Finset.card_le_card sub
  have c1 := Finset.card_union_le (Finset.range 126943) S
  have c2 := Finset.card_union_le (Finset.range 126943 ∪ S) T
  rw [Finset.card_range] at c1
  change T.card ≤ K at ht
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn, rfl⟩, rfl⟩

-- Bound the large simple prime count for each fixed pair q+1 = 2z.
def H1 : Prop :=
  ∀ w : Fin 63472, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let z : ℕ := w.val
    let q := 2*z-1
    z ∈ S → z%3 = 1 → S.card ≤ 117 →
    (19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n) →
    (∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) ∧ r < 126943 → r = q) →
    (padicValNat 2 n % 32 = 16 → 40422 ≤ z) →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p^2 ∣ n)).card ≤ K

-- Bound the large simple prime count for each fixed pair q+1 = 4z.
def H2 : Prop :=
  ∀ w : Fin 31736, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let z : ℕ := w.val
    let q := 4*z-1
    z ∈ S → z%3 = 2 → S.card ≤ 57 →
    (19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n) →
    (∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) ∧ r < 126943 → r = q) →
    64 ∣ padicValNat 2 n →
    (n.primeFactors.filter (fun p => 126943 ≤ p ∧ ¬ p^2 ∣ n)).card ≤ K

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro h1 h2
  choose K1 b1 using h1
  choose K2 b2 using h2
  let K := max (Finset.univ.sup K1) (Finset.univ.sup K2)
  obtain ⟨A, bound⟩ := bound_from_tail K
  refine ⟨A, ?_⟩
  intro n hn hns S hS hg hprod h4 h3 h5 h7 h19 hadm h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hgap
  dsimp only
  rintro ⟨q, ⟨⟨qe,qhi⟩, qlo, z, hz, _, shape⟩, unique⟩
  have hzlo := hge z hz
  have sizes := kernel_size hz (fun x hx => (hg x hx).2) hprod
  have shapes := direct_pair qhi hzlo unique shape
  have low := fun hm => low_residue_shape hn hm hS hz hzlo qhi unique shape hthin
  rcases shapes with ⟨e, mod⟩ | ⟨e, mod⟩
  · let w : Fin 63472 := ⟨z, by clear * - e qhi; omega⟩
    have eq : 2*w.val-1 = q := by change _ * z - 1 = q; clear * - e; omega
    have card : S.card ≤ 117 := by clear * - sizes e qhi; omega
    have step := b1 w n hn hns S hS hg hprod h4 h3 h5 h7 h19 hadm h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hgap hz mod card
    rw [eq] at step
    have tail := step qe unique (fun hm => (low hm).1)
    exact bound n hn S hS (by clear * - card; omega) (tail.trans
      ((Finset.le_sup (f := K1) (Finset.mem_univ w)).trans (le_max_left _ _)))
  · let w : Fin 31736 := ⟨z, by clear * - e qhi; omega⟩
    have eq : 4*w.val-1 = q := by change _ * z - 1 = q; clear * - e; omega
    have card : S.card ≤ 57 := by clear * - sizes e qhi; omega
    have step := b2 w n hn hns S hS hg hprod h4 h3 h5 h7 h19 hadm h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hgap hz mod card
    rw [eq] at step
    have high : 64 ∣ padicValNat 2 n := by
      by_contra h
      have hl : padicValNat 2 n % 32 = 16 := by clear * - h h16 h32; omega
      obtain ⟨_, he, _⟩ := low hl
      clear * - he e hzlo; omega
    have tail := step qe unique high
    exact bound n hn S hS (by clear * - card; omega) (tail.trans
      ((Finset.le_sup (f := K2) (Finset.mem_univ w)).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1
