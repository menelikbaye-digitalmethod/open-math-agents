import FormalConjectures.Wikipedia.RefactorableNumber

/-!
Colton's Conjecture (1999): infinitely many consecutive refactorable pairs `(z² - 1, z²)`.
A square-divisor sieve on a CRT progression makes the cofactors of the prescribed powers of 2 and 3
squarefree with few prime factors, so both divisor counts divide the prescribed prime powers.
-/

namespace OMARefacPairs

open Finset

private def bad (H M r p : ℕ) : Finset ℕ :=
  if p.Coprime M then (range H).filter (fun k => p ^ 2 ∣ r + M * k) else ∅

private lemma bad_card (H M r p : ℕ) : (bad H M r p).card ≤ H / p ^ 2 + 1 := by
  unfold bad; split_ifs with hp
  · rw [← card_range (H / p ^ 2 + 1)]
    refine card_le_card_of_injOn (· / p ^ 2)
      (fun k hk => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 hk).1).le)))
      fun k hk l hl he => ?_
    have h := Nat.ModEq.cancel_left_of_coprime (hp.pow_left 2)
      (((mem_filter.1 hk).2.modEq_zero_nat.trans (mem_filter.1 hl).2.modEq_zero_nat.symm).add_left_cancel' r)
    dsimp only at he
    rw [← Nat.mod_add_div k (p ^ 2), ← Nat.mod_add_div l (p ^ 2), show k % p ^ 2 = l % p ^ 2 from h, he]
  · simp

private lemma badUpTo_card (H M r N : ℕ) :
    (((range N).biUnion fun j => bad H M r (j + 5)).card : ℚ) ≤ H / 4 - H / ((N : ℚ) + 4) + N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : (((range (n + 1)).biUnion fun j => bad H M r (j + 5)).card : ℚ) ≤
        (((range n).biUnion fun j => bad H M r (j + 5)).card : ℚ) + (bad H M r (n + 5)).card := by
      have h1 : ((range (n + 1)).biUnion fun j => bad H M r (j + 5)).card ≤
          ((range n).biUnion fun j => bad H M r (j + 5)).card + (bad H M r (n + 5)).card := by
        simpa [range_add_one, add_comm] using
          card_union_le (bad H M r (n + 5)) ((range n).biUnion fun j => bad H M r (j + 5))
      exact_mod_cast h1
    have hb : ((bad H M r (n + 5)).card : ℚ) ≤ (H : ℚ) / ((n : ℚ) + 5) ^ 2 + 1 :=
      (Nat.cast_le.mpr (bad_card H M r (n + 5))).trans <| by
        push_cast; gcongr
        have hdiv := Nat.cast_div_le (α := ℚ) (m := H) (n := (n + 5) ^ 2)
        push_cast at hdiv; exact hdiv
    have hd : (H : ℚ) / ((n : ℚ) + 5) ^ 2 ≤ H / ((n : ℚ) + 4) - H / ((n : ℚ) + 5) := by
      have h4 : (0 : ℚ) < n + 4 := by positivity
      have h5 : (0 : ℚ) < n + 5 := by positivity
      field_simp; nlinarith [show (0 : ℚ) ≤ H by positivity]
    push_cast; rw [show (n : ℚ) + 1 + 4 = n + 5 by ring]; linarith

private lemma sieve (M r : ℕ) (hM : 32 ≤ M) (hr : r ≤ 2 * M) (hr₀ : 0 < r) :
    ∃ k < M ^ 3, ∀ d < 3, ∀ p ≥ 5, p.Coprime M → ¬ p ^ 2 ∣ r + d + M * k := by
  classical
  let H := M ^ 3; let N := 2 * M ^ 2
  let B := (range 3).biUnion fun d => (range N).biUnion fun j => bad H M (r + d) (j + 5)
  have hB : (B.card : ℚ) ≤ 3 * ((H : ℚ) / 4 + N) := calc
    _ ≤ ∑ d ∈ range 3, ((((range N).biUnion fun j => bad H M (r + d) (j + 5)).card) : ℚ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ range 3, ((H : ℚ) / 4 + N) := sum_le_sum fun d _ => by
        linarith [badUpTo_card H M (r + d) N, show (0 : ℚ) ≤ H / ((N : ℚ) + 4) by positivity]
    _ = _ := by simp; ring
  have hsmall : B.card < (range H).card := by
    rw [card_range]
    suffices (B.card : ℚ) < H by exact_mod_cast this
    refine hB.trans_lt ?_
    dsimp [H, N]; push_cast
    have hm : (32 : ℚ) ≤ M := by exact_mod_cast hM
    nlinarith [mul_nonneg (sq_nonneg (M : ℚ)) (sub_nonneg.mpr hm), show (0 : ℚ) < M ^ 2 by positivity]
  obtain ⟨k, hk, hkb⟩ := exists_mem_notMem_of_card_lt_card hsmall
  replace hk := mem_range.1 hk
  refine ⟨k, hk, fun d hd p hp hc hdiv => hkb ?_⟩
  have hle := Nat.le_of_dvd (by omega : 0 < r + d + M * k) hdiv
  have hbound : p < N := by
    by_contra! hn
    dsimp [H, N] at *
    nlinarith [Nat.mul_le_mul_left M hk.le, Nat.mul_le_mul hn hn, Nat.pow_le_pow_left hM 4]
  refine mem_biUnion.2 ⟨d, mem_range.2 hd, mem_biUnion.2 ⟨p - 5, mem_range.2 (by omega), ?_⟩⟩
  rw [Nat.sub_add_cancel hp, bad, if_pos hc]
  exact mem_filter.2 ⟨mem_range.2 hk, hdiv⟩

private lemma construct (a e : ℕ) (ha : 1 ≤ a) :
    let M := 3 ^ (a + 1) * 2 ^ (e + 3)
    ∃ z u v : ℕ, M ≤ z ∧ z ≤ M ^ 5 ∧ z = 3 ^ a * u ∧ z ^ 2 = 2 ^ (e + 3) * v + 1 ∧
      Squarefree u ∧ Squarefree v ∧ Nat.Coprime 3 u ∧ Nat.Coprime 2 v := by
  let A := 3 ^ (a + 1); let T := 2 ^ (e + 3); let M := A * T
  have hAT : A.Coprime T := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  let w := Nat.chineseRemainder hAT (3 ^ a) (1 + 2 ^ (e + 2))
  have hw : w.1 < M := Nat.chineseRemainder_lt_mul hAT _ _ (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  have hA : 9 ≤ A := show 3 ^ 2 ≤ 3 ^ (a + 1) from Nat.pow_le_pow_right (by decide) (by omega)
  have hT : 8 ≤ T := show 2 ^ 3 ≤ 2 ^ (e + 3) from Nat.pow_le_pow_right (by decide) (by omega)
  have hM : 32 ≤ M := by dsimp [M]; nlinarith [Nat.mul_le_mul hA hT]
  let r := w.1 + M - 1
  obtain ⟨k, hk, hs⟩ := sieve M r hM (by omega) (by omega)
  let z := r + 1 + M * k
  have hz : z = w.1 + M * (k + 1) := by dsimp [z, r]; rw [Nat.mul_add, mul_one]; omega
  have hlow : M ≤ z := by rw [hz]; nlinarith
  have hhigh : z ≤ M ^ 5 := by
    rw [hz]
    nlinarith [Nat.mul_le_mul_left M (show k + 1 ≤ M ^ 3 by omega),
      Nat.mul_le_mul_left (M ^ 4) (show 2 ≤ M by omega), Nat.le_self_pow (by decide : 4 ≠ 0) (a := M)]
  have heq : z ≡ w.1 [MOD M] := by rw [hz, mul_comm M]; exact Nat.add_mul_modulus_modEq_iff.2 .rfl
  have h₁ : 3 ^ a ≤ z := by
    have : A ≤ M := Nat.le_of_dvd (by omega) (dvd_mul_right _ _)
    dsimp [A] at this; rw [pow_succ] at this; omega
  have h₂ : 1 + 2 ^ (e + 2) ≤ z := by
    have : T ≤ M := Nat.le_of_dvd (by omega) (dvd_mul_left _ _)
    dsimp [T] at this; rw [show e + 3 = e + 2 + 1 by omega, pow_succ] at this
    have := Nat.two_pow_pos (e + 2); omega
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add h₁).1 ((heq.of_dvd (dvd_mul_right A T)).trans w.2.1).symm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add h₂).1 ((heq.of_dvd (dvd_mul_left T A)).trans w.2.2).symm
  let u := 1 + 3 * i; let v₁ := 1 + 2 * j; let v₂ := 1 + 2 ^ (e + 1) * v₁; let v := v₁ * v₂
  have hzu : z = 3 ^ a * u := by rw [hi]; dsimp [A, u]; ring
  have hz₁ : z = 2 ^ (e + 2) * v₁ + 1 := by rw [hj]; dsimp [T, v₁]; ring
  have hz₂ : z + 1 = 2 * v₂ := by rw [hz₁]; dsimp [v₂]; ring
  have hzv : z ^ 2 = 2 ^ (e + 3) * v + 1 := by rw [hz₁]; dsimp [v, v₂]; ring
  have hcu : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.2 (by dsimp [u]; omega)
  have hcv : Nat.Coprime 2 v := Nat.coprime_mul_iff_right.2
    ⟨Nat.prime_two.coprime_iff_not_dvd.2 (by dsimp [v₁]; omega),
     Nat.prime_two.coprime_iff_not_dvd.2 (by dsimp [v₂]; rw [pow_succ', mul_assoc]; omega)⟩
  have hnd : ∀ p ≥ 5, p.Prime → ∀ d < 3, ¬ p ^ 2 ∣ r + d + M * k := fun p h5 hp d hd =>
    hs d hd p h5 (Nat.coprime_mul_iff_right.2
      ⟨(hp.coprime_iff_not_dvd.2 fun h => by have := Nat.le_of_dvd (by decide) h; omega).pow_right _,
       (hp.coprime_iff_not_dvd.2 fun h => by have := Nat.le_of_dvd (by decide) h; omega).pow_right _⟩)
  have h3z : 3 ∣ z := hzu ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a ≠ 0)) u
  have hsu : Squarefree u := Nat.squarefree_iff_prime_squarefree.2 fun p hp h => by
    have hsq : p ^ 2 ∣ z := hzu ▸ dvd_mul_of_dvd_right (by simpa [pow_two] using h) _
    by_cases h5 : 5 ≤ p
    · exact hnd p h5 hp 1 (by decide) hsq
    have := hp.two_le; interval_cases p
    · have h2z : 2 ∣ z := (dvd_pow_self 2 two_ne_zero).trans hsq
      rw [hz₁, show e + 2 = e + 1 + 1 by omega, pow_succ', mul_assoc] at h2z; omega
    · exact Nat.prime_three.coprime_iff_not_dvd.1 hcu ((dvd_mul_right 3 3).trans h)
    · norm_num at hp
  have hsv : Squarefree v := Nat.squarefree_iff_prime_squarefree.2 fun p hp h => by
    have hpd : p ∣ v := (dvd_mul_right p p).trans h
    by_cases h5 : 5 ≤ p
    · let x := 2 ^ (e + 2) * v₁
      have hx : x = r + 0 + M * k := by dsimp [x, z] at *; omega
      have hy : z + 1 = r + 2 + M * k := by dsimp [z]; omega
      have hd : p ^ 2 ∣ x * (z + 1) := by
        rw [show x * (z + 1) = 2 ^ (e + 3) * v by rw [hz₂]; dsimp [x, v]; ring]
        exact dvd_mul_of_dvd_right (by simpa [pow_two] using h) _
      by_cases hpx : p ∣ x
      · have hpy : ¬ p ∣ z + 1 := fun hy' => by
          have : p ∣ 2 := (Nat.dvd_add_right hpx).1 (by rwa [show z + 1 = x + 2 by dsimp [x]; omega] at hy')
          have := Nat.le_of_dvd (by decide) this; omega
        exact hnd p h5 hp 0 (by decide) (hx ▸ ((hp.coprime_iff_not_dvd.2 hpy).pow_left 2).dvd_of_dvd_mul_right hd)
      · exact hnd p h5 hp 2 (by decide) (hy ▸ ((hp.coprime_iff_not_dvd.2 hpx).pow_left 2).dvd_of_dvd_mul_left hd)
    · have := hp.two_le; interval_cases p
      · exact Nat.prime_two.coprime_iff_not_dvd.1 hcv hpd
      · have := dvd_mul_of_dvd_right hpd (2 ^ (e + 3))
        have hz3 := dvd_mul_of_dvd_left h3z z
        rw [← pow_two, hzv] at hz3; omega
      · norm_num at hp
  exact ⟨z, u, v, hlow, hhigh, hzu, hzv, hsu, hsv, hcu, hcv⟩

private def K0 : ℕ := 2 ^ 128

private lemma few_primes {m a : ℕ} (hm : Squarefree m) (ha : 16 * K0 ≤ a)
    (hsize : m ≤ 2 ^ (50 * a)) : 2 * m.primeFactors.card ≤ a := by
  let s := m.primeFactors.filter (· < K0); let t := m.primeFactors.filter (¬ · < K0)
  have hs : s.card ≤ K0 := by
    rw [← card_range K0]; exact card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
  have ht : 2 ^ (128 * t.card) ≤ 2 ^ (50 * a) := calc
    _ = ∏ _ ∈ t, K0 := by simp [K0, pow_mul]
    _ ≤ ∏ p ∈ t, p := prod_le_prod' fun p hp => Nat.le_of_not_gt (mem_filter.1 hp).2
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod_of_subset_of_one_le (filter_subset _ _) (by intros; omega)
        fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
    _ = m := Nat.prod_primeFactors_of_squarefree hm
    _ ≤ _ := hsize
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 ht
  have hsum : s.card + t.card = m.primeFactors.card := card_filter_add_card_filter_not (· < K0)
  omega

private lemma refact {p m e k b : ℕ} (hp : p.Prime) (hm : Squarefree m)
    (hc : p.Coprime m) (hk : k ≠ 0) (hk' : k + 1 = p) (he : e + 1 = p ^ b)
    (hb : b + m.primeFactors.card ≤ e) : (p ^ e * m ^ k).IsRefactorable := by
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (pow_pos (Nat.pos_of_ne_zero hm.ne_zero) _), ?_⟩
  have htau : (m ^ k).divisors.card = (k + 1) ^ m.primeFactors.card := by
    rw [Nat.card_divisors (pow_ne_zero _ hm.ne_zero), Nat.primeFactors_pow m hk, ← prod_const]
    exact prod_congr rfl fun q hq => by
      simp [Nat.factorization_pow, Nat.factorization_eq_one_of_squarefree hm
        (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)]
  rw [((hc.pow_left e).pow_right k).card_divisors_mul, Nat.divisors_prime_pow hp, card_map,
    card_range, htau, hk', he, ← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p hb) _

private lemma growth3 (b : ℕ) : 2 * b + 1 ≤ 3 ^ b := by
  induction b with | zero => decide | succ n ih => rw [pow_succ]; omega

theorem main : type_of% @RefactorableNumber.infinitely_many_consecutive_refactorable_pairs := by
  refine Set.infinite_of_forall_exists_gt fun L => ?_
  have hK0 : 1 ≤ K0 := Nat.one_le_pow 128 2 (by decide)
  let b := L + 16 * K0 + 1
  obtain ⟨a, hab⟩ := (by decide : Odd (3 : ℕ)).pow (n := b)
  have hb := growth3 b
  have ha : 16 * K0 ≤ a := by omega
  let c := Nat.log 2 a + 1
  have hc : a < 2 ^ c := Nat.lt_pow_succ_log_self (by decide) a
  have hc' : 2 ^ c ≤ 2 * a := by
    dsimp [c]; rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hc₃ : 3 ≤ c := by
    by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) (show c ≤ 2 by omega); omega
  have h2c : 2 * c + 1 ≤ 2 ^ c := (show ∀ k, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k from fun k hk => by
    induction k, hk using Nat.le_induction with | base => decide | succ n _ ih => rw [pow_succ]; omega) c hc₃
  let e := 2 ^ c - 4
  let M := 3 ^ (a + 1) * 2 ^ (e + 3)
  obtain ⟨z, u, v, hM, hz, hzu, hzv, hsu, hsv, hcu, hcv⟩ := construct a e (by omega)
  have hzz : z ^ 2 ≤ 2 ^ (50 * a) := by
    have hMb : M ≤ 2 ^ (5 * a) := calc
      M ≤ 4 ^ (a + 1) * 2 ^ (e + 3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2 ^ (2 * (a + 1) + (e + 3)) := by rw [pow_add 2 (2 * (a + 1)), pow_mul]; rfl
      _ ≤ 2 ^ (5 * a) := Nat.pow_le_pow_right (by decide) (by omega)
    calc z ^ 2 ≤ (M ^ 5) ^ 2 := Nat.pow_le_pow_left hz 2
      _ ≤ ((2 ^ (5 * a)) ^ 5) ^ 2 := by gcongr
      _ = 2 ^ (50 * a) := by rw [← pow_mul, ← pow_mul, show 5 * a * (5 * 2) = 50 * a by ring]
  have hub := few_primes hsu ha ((hzu ▸ Nat.le_mul_of_pos_left u (by positivity)).trans
    ((Nat.le_self_pow two_ne_zero z).trans hzz))
  have hvb := few_primes hsv ha ((Nat.le_mul_of_pos_left v (by positivity)).trans
    ((by omega : 2 ^ (e + 3) * v ≤ z ^ 2).trans hzz))
  have hr₁ := refact (p := 2) (e := e + 3) (k := 1) (b := c) Nat.prime_two hsv hcv (by decide) rfl (by omega) (by omega)
  have hr₂ := refact (p := 3) (e := a * 2) (k := 2) (b := b) Nat.prime_three hsu hcu (by decide) rfl (by omega) (by omega)
  refine ⟨2 ^ (e + 3) * v, ⟨by simpa using hr₁, hzv ▸ (by simpa only [hzu, mul_pow, ← pow_mul] using hr₂)⟩, ?_⟩
  have := growth3 (a + 1)
  have : 3 ^ (a + 1) ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
  have := Nat.le_self_pow (a := z) two_ne_zero
  omega

end OMARefacPairs

theorem OMA.solution : type_of% @RefactorableNumber.infinitely_many_consecutive_refactorable_pairs :=
  OMARefacPairs.main
