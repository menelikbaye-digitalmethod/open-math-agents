import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @drdedge
-- uses note #198143
-- @MechaNuggan observed a dyadic divisibility constraint on the index j.
-- For the simple odd primes P of n, draw p → q when q divides p+1.
-- The unitary product identity gives each q at most one incoming edge.
-- H1 bounds the remaining terminals and H2 bounds the length of descending paths.
-- Write e = 2^s * t with t odd. For s ≥ 3, the k distinct primes of the form
-- 2 * 3^j - 1 dividing 3^e + 1 all divide 2^(4*t) + 1. Their product gives
-- 2^(s-2) * k^2 + k ≤ 4*t. Thus H1 may omit these primes when t ≤ 2^s,
-- since at most three can occur in that range. Every terminal dividing
-- the seed 3^e + 1 is of this form: its successor factors are 2 and 3,
-- and −1 is a square modulo the terminal prime.
-- At most D+1 primes lie above each terminal on its unique incoming path.
-- The resulting bound on the number of prime factors gives finiteness by
-- the fixed-prime-count theorem of Subbarao and Warren in the first reduction.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow)

def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    let T := P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1)
    let e := n.factorization 3
    (T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧
      p ∣ 3^e+1))).card ≤ L

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    ∃ rank : ℕ → ℕ, (∀ p ∈ P, rank p ≤ D) ∧
      ∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → rank q < rank p

/-- Disjoint incoming paths bound a finite support by terminal count and path height. -/
theorem support_le_terminal_height (P T : Finset ℕ) (parent rank : ℕ → ℕ) (D : ℕ)
    (height : ∀ p ∈ P, rank p ≤ D)
    (step : ∀ p ∈ P, p ∉ T → ∃ q ∈ P, rank q < rank p ∧ parent q = p) :
    P.card ≤ (D + 1) * T.card := by
  have covers (k p : ℕ) (hp : p ∈ P) (hk : rank p = k) :
      ∃ i ≤ k, ∃ t ∈ T, parent^[i] t = p := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      by_cases ht : p ∈ T
      · exact ⟨0, Nat.zero_le _, p, ht, rfl⟩
      obtain ⟨q, hq, hlt, hparent⟩ := step p hp ht
      obtain ⟨i, hi, t, hT, hiter⟩ := ih (rank q) (hk ▸ hlt) q hq rfl
      refine ⟨i + 1, by omega, t, hT, ?_⟩
      rw [Function.iterate_succ_apply', hiter, hparent]
  let pool := (Finset.range (D + 1)).product T
  have sub : P ⊆ pool.image (fun x : ℕ × ℕ => parent^[x.1] x.2) := by
    intro p hp
    obtain ⟨i, hi, t, ht, hit⟩ := covers (rank p) p hp rfl
    exact Finset.mem_image.mpr ⟨(i,t), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans (height p hp))), ht⟩, hit⟩
  calc
    P.card ≤ _ := Finset.card_le_card sub
    _ ≤ pool.card := Finset.card_image_le
    _ = _ := by simp [pool, Finset.card_product]

/-- A terminal prime in the successor graph is one with no simple-prime successor. -/
theorem shifted_support_card_bound (P : Finset ℕ) (rank : ℕ → ℕ) (D : ℕ)
    (height : ∀ p ∈ P, rank p ≤ D)
    (down : ∀ p ∈ P, ∀ q ∈ P, q ∣ p + 1 → rank q < rank p)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p + 1 → q ∣ r + 1 → p = r) :
    P.card ≤ (D + 1) * (P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p + 1)).card := by
  classical
  let parent (q : ℕ) :=
    if h : ∃ p ∈ P, q ∣ p+1 then h.choose else 0
  refine support_le_terminal_height _ _ parent rank D height ?_
  intro p hp ht
  have he : ∃ q ∈ P, q ∣ p+1 := by
    by_contra! hn
    exact ht (Finset.mem_filter.mpr ⟨hp, hn⟩)
  obtain ⟨q, hq, hqp⟩ := he
  have hx : ∃ r ∈ P, q ∣ r+1 := ⟨p, hp, hqp⟩
  refine ⟨q, hq, down p hp q hq hqp, ?_⟩
  simpa only [parent, dif_pos hx] using
    unique q hq hx.choose hx.choose_spec.1 p hp hx.choose_spec.2 hqp


theorem bounded_stat_of_finite_fibers (U : ℕ → Prop) (count stat : ℕ → ℕ) (K : ℕ)
    (fib : ∀ k, {n | U n ∧ count n = k}.Finite) :
    ∃ A, ∀ n, U n → count n ≤ K → stat n ≤ A := by
  classical
  have fin := (Set.finite_Iic K).biUnion fun k _ => fib k
  refine ⟨fin.toFinset.sup stat, fun n hu hc => Finset.le_sup ?_⟩
  exact fin.mem_toFinset.mpr (Set.mem_biUnion (x := count n) hc ⟨hu, rfl⟩)

theorem prime_count_le_simple_card_add_two (n : ℕ) :
    n.primeFactors.card ≤
      ((n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))).card + 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  have sub : n.primeFactors ⊆ insert 2 (insert 3 P) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    by_cases h3 : p = 3
    · simp [h3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2, hp⟩, fun h => h3 (Finset.mem_singleton.mp h)⟩))
  have hcard := Finset.card_le_card sub
  have first := Finset.card_insert_le 2 (insert 3 P)
  have second := Finset.card_insert_le 3 P
  change _ ≤ P.card + 2
  omega

theorem valuation_bound_of_terminal_height (U C : ℕ → Prop) (v : ℕ → ℕ) (L D : ℕ)
    (fib : ∀ k, {n | U n ∧ n.primeFactors.card = k}.Finite)
    (unique : ∀ n, U n → C n →
      let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
      ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p = r)
    (leaves : ∀ n, U n → C n →
      let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
      (P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)).card ≤ L)
    (ranking : ∀ n, U n → C n →
      let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
      ∃ rank : ℕ → ℕ, (∀ p ∈ P, rank p ≤ D) ∧
        ∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → rank q < rank p) :
    ∃ A, ∀ n, U n → C n → v n ≤ A := by
  obtain ⟨A, hA⟩ := bounded_stat_of_finite_fibers U (fun n => n.primeFactors.card)
    v ((D+1)*L+2) fib
  refine ⟨A, fun n hn hc => hA n hn ?_⟩
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  obtain ⟨rank, top, down⟩ := ranking n hn hc
  have h := shifted_support_card_bound P rank D top down (unique n hn hc)
  exact (prime_count_le_simple_card_add_two n).trans
    (Nat.add_le_add_right (h.trans (Nat.mul_le_mul_left (D+1) (leaves n hn hc))) 2)

/-- A square root of −3 would produce a nontrivial cube root of unity modulo p. -/
theorem neg_three_nonsquare (p : ℕ) [Fact p.Prime] (hp : 3 < p) (hmod : p % 3 = 2) :
    ¬ IsSquare (-(3 : ZMod p)) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 2)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hthree : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 3)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  rintro ⟨x,hx⟩
  let w := (x - 1) / 2
  have hw : w^2+w+1 = 0 := by
    dsimp [w]
    field_simp
    linear_combination -hx
  have hw0 : w ≠ 0 := by
    rintro h
    simp [h] at hw
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hflt := ZMod.pow_card_sub_one_eq_one hw0
  have hpform : p-1 = 3*(p/3)+1 := by omega
  rw [hpform,pow_succ,pow_mul,hw3,one_pow,one_mul] at hflt
  rw [hflt] at hw
  apply hthree
  linear_combination hw


theorem three_nonsquare_of_root_neg_one (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hmod : p % 3 = 2) (i : ZMod p) (hi : i * i = -1) :
    ¬ IsSquare (3 : ZMod p) := by
  rintro ⟨x,hx⟩
  apply neg_three_nonsquare p hp hmod
  refine ⟨i*x, ?_⟩
  calc
    -(3 : ZMod p) = (i*i)*(x*x) := by rw [hi, ← hx]; ring
    _ = _ := by ring

theorem smooth_seed_euler (p j e : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hj : 0 < j) (hform : p+1 = 2*3^j)
    (he : Even e) (hdiv : p ∣ 3^e+1) :
    (3 : ZMod p) ^ (p/2) = -1 := by
  have hmod : p % 3 = 2 := by
    have hd := dvd_pow_self 3 (Nat.ne_of_gt hj)
    omega
  have hthree : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 3)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have heq : (3 : ZMod p)^e = -1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨k, rfl⟩ := he
  have hi : ((3 : ZMod p)^k)*3^k = -1 := by simpa [pow_add] using heq
  have hns := three_nonsquare_of_root_neg_one p hp hmod _ hi
  have heuler := FiniteField.isSquare_iff (F := ZMod p) (by simpa [ZMod.ringChar_zmod_n] using (by omega : p ≠ 2)) hthree
  rw [ZMod.card] at heuler
  have h1 : (3 : ZMod p)^(p/2) ≠ 1 := fun h => hns (heuler.mpr h)
  have h2 : (3 : ZMod p)^(p/2) * 3^(p/2) = 1 := by
    rw [← pow_add, show p/2 + p/2 = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hthree
  exact (mul_self_eq_one_iff.mp h2).resolve_left h1


theorem same_dyadic_exponent {R : Type*} [Ring R] (x : R) (hneq : (1:R) ≠ -1)
    (s t u v : ℕ) (hu : Odd u) (hv : Odd v)
    (hs : x^(2^s*u) = -1) (ht : x^(2^t*v) = -1) : s = t := by
  have not_lt (r w a b : ℕ) (ha : Odd a)
      (hsmall : x^(2^r*a) = -1) (hbig : x^(2^w*b) = -1) : ¬r < w := by
    intro hlt
    let k := w - r - 1
    have hw : w = r+(k+1) := by dsimp [k]; omega
    have match_exp : (2^r*a)*(2^(k+1)*b) = (2^w*b)*a := by rw [hw, pow_add]; ring
    have even_mul : Even (2^(k+1)*b) := by
      refine ⟨2^k*b, ?_⟩
      rw [pow_succ]
      ring
    apply hneq
    calc
      (1:R) = (-1:R)^(2^(k+1)*b) := even_mul.neg_one_pow.symm
      _ = x^((2^r*a)*(2^(k+1)*b)) := by rw [pow_mul x (2^r*a), hsmall]
      _ = x^((2^w*b)*a) := congrArg (fun l : ℕ => x^l) match_exp
      _ = -1 := by rw [pow_mul, hbig, ha.neg_one_pow]
  have := not_lt s t u v hu hs ht
  have := not_lt t s v u hv ht hs
  omega


theorem dyadic_valuation_of_pow_neg_one (p e f : ℕ) (x : ZMod p) (hp : 2 < p)
    (he : 0 < e) (hf : 0 < f) (hx : x^e = -1) (hy : x^f = -1) :
    padicValNat 2 e = padicValNat 2 f := by
  have hn : (1 : ZMod p) ≠ -1 := by
    intro h
    have ht : (2 : ZMod p) = 0 := by linear_combination h
    exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp ht))
  obtain ⟨s,u,hu,hs⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  obtain ⟨t,v,hv,ht⟩ := Nat.exists_eq_two_pow_mul_odd hf.ne'
  have eq := same_dyadic_exponent x hn s t u v hu hv (hs ▸ hx) (ht ▸ hy)
  have val (a k : ℕ) (ho : Odd k) : padicValNat 2 (2^a*k) = a := by
    rw [padicValNat.mul (by positivity) (by obtain ⟨l,hl⟩ := ho; omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)), add_zero]
  simpa only [hs,ht,val _ _ hu,val _ _ hv] using eq

theorem smooth_seed_exact_cost (p j e : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hj : 0 < j) (hform : p+1 = 2*3^j)
    (he : Even e) (hepos : 0 < e) (hdiv : p ∣ 3^e+1) :
    padicValNat 2 e = padicValNat 2 (3^j-1) := by
  have hy := smooth_seed_euler p j e hp hj hform he hdiv
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have hx : (3 : ZMod p)^e = -1 := eq_neg_of_add_eq_zero_left hz
  have v := dyadic_valuation_of_pow_neg_one p e (p/2) 3 (by omega) hepos (by omega) hx hy
  rwa [show p/2 = 3^j-1 by omega] at v


theorem three_pow_at_two {j : ℕ} (h : 4 ∣ 3 ^ j - 1) : Even j ∧ 8 ∣ 3 ^ j - 1 := by
  have hpos : 0 < (3 : ℕ) ^ j := Nat.pow_pos (by decide)
  have he : Even j := by
    by_contra hn
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn
    have hh : 3 ^ j ≡ 3 [MOD 4] := by
      rw [hk, pow_add, pow_mul]
      simpa using ((show (3 : ℕ) ^ 2 ≡ 1 [MOD 4] by decide).pow k).mul_right 3
    change 3 ^ j % 4 = 3 % 4 at hh
    omega
  refine ⟨he, ?_⟩
  obtain ⟨k,hk⟩ := he
  have hh : 3 ^ j ≡ 1 [MOD 8] := by
    rw [show j = 2 * k by omega, pow_mul]
    simpa using (show (3 : ℕ) ^ 2 ≡ 1 [MOD 8] by decide).pow k
  change 3 ^ j % 8 = 1 % 8 at hh
  omega

theorem direct_cost {s j : ℕ} (hs : 3 ≤ s) (h : 2 ^ s ∣ 3 ^ j - 1) :
    2 ^ (s - 2) ∣ j := by
  by_cases hj : j = 0
  · simp [hj]
  have hjp : 1 < (3 : ℕ) ^ j := Nat.one_lt_pow hj (by decide)
  have hlt : 3 ^ j - 1 ≠ 0 := by omega
  have h4 : 4 ∣ 3 ^ j - 1 := (show (2:ℕ) ^ 2 ∣ 2 ^ s from pow_dvd_pow 2 (by omega)).trans h
  have he := (three_pow_at_two h4).1
  have hv := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hj he
  have h2 : padicValNat 2 2 = 1 := padicValNat_self
  have h4v : padicValNat 2 4 = 2 := by
    simpa using padicValNat.prime_pow (p := 2) 2
  change padicValNat 2 (3 ^ j - 1) + 1 =
      padicValNat 2 4 + padicValNat 2 2 + padicValNat 2 j at hv
  have hl : s ≤ padicValNat 2 (3 ^ j - 1) := (padicValNat_dvd_iff_le hlt).mp h
  exact (padicValNat_dvd_iff_le hj).mpr (by omega)

theorem exact_cost_odd_quotient {s j : ℕ} (hs : 3 ≤ s) (hj : 0 < j)
    (h : padicValNat 2 (3 ^ j - 1) = s) :
    2 ^ (s - 2) ∣ j ∧ Odd (j / 2 ^ (s - 2)) := by
  have hx : 3 ^ j - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hj.ne' (by decide))
  have hdiv : 2 ^ s ∣ 3 ^ j - 1 := (padicValNat_dvd_iff_le hx).mpr (by omega)
  have hd := direct_cost hs hdiv
  refine ⟨hd, Nat.not_even_iff_odd.mp ?_⟩
  intro he
  have he' : 2 ∣ j / 2 ^ (s - 2) := even_iff_two_dvd.mp he
  have hn : 2 ^ ((s - 2) + 1) ∣ j := by
    rw [pow_succ]
    convert Nat.mul_dvd_mul_left (2 ^ (s - 2)) he' using 1
    exact (Nat.mul_div_cancel' hd).symm
  have hl := (padicValNat_dvd_iff_le hj.ne').mp hn
  have h4 : 4 ∣ 3 ^ j - 1 := (show (2:ℕ) ^ 2 ∣ 2 ^ s from pow_dvd_pow 2 (by omega)).trans hdiv
  have hv := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hj.ne'
    (three_pow_at_two h4).1
  have h2 : padicValNat 2 2 = 1 := padicValNat_self
  have h4v : padicValNat 2 4 = 2 := by simpa using padicValNat.prime_pow (p := 2) 2
  change padicValNat 2 (3 ^ j - 1) + 1 =
      padicValNat 2 4 + padicValNat 2 2 + padicValNat 2 j at hv
  omega


theorem odd_indices_lower_bound (I : Finset ℕ) (ho : ∀ i ∈ I, Odd i) :
    I.card ^ 2 ≤ ∑ i ∈ I, i := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a I ha ih =>
    have hn : a ∉ I := fun h => lt_irrefl _ (ha a h)
    obtain ⟨k,hk⟩ := ho a (Finset.mem_insert_self _ _)
    have hIo := fun i hi => ho i (Finset.mem_insert_of_mem hi)
    have hinj : Set.InjOn (fun i : ℕ => i / 2) I := by
      intro x hx y hy h
      change x / 2 = y / 2 at h
      obtain ⟨v,hv⟩ := hIo x hx
      obtain ⟨w,hw⟩ := hIo y hy
      omega
    have hsub : I.image (fun i => i / 2) ⊆ Finset.range k := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv⟩ := hIo i hi
      have := ha i hi
      exact Finset.mem_range.mpr (by omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    have hh := ih hIo
    rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn]
    nlinarith

theorem square_leaf_budget {m e : ℕ} {J : Finset ℕ}
    (hd : ∀ j ∈ J, m ∣ j) (ho : ∀ j ∈ J, Odd (j / m))
    (hb : ∑ j ∈ J, j ≤ e) : m * J.card ^ 2 ≤ e := by
  let I := J.image (fun j => j / m)
  have heq (j) (hj : j ∈ J) : m * (j / m) = j := Nat.mul_div_cancel' (hd j hj)
  have hi : Set.InjOn (fun j => j / m) J := by
    intro x hx y hy h
    change x / m = y / m at h
    rw [← heq x hx, ← heq y hy, h]
  have hodd : ∀ i ∈ I, Odd i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ho j hj
  have hcard : I.card = J.card := Finset.card_image_of_injOn hi
  have hsum : m * (∑ i ∈ I, i) = ∑ j ∈ J, j := by
    rw [Finset.mul_sum, Finset.sum_image hi]
    exact Finset.sum_congr rfl heq
  have h := Nat.mul_le_mul_left m (odd_indices_lower_bound I hodd)
  rw [hcard, hsum] at h
  exact h.trans hb

/-- Transfer all direct smooth prime divisors of the first seed to the same second seed. -/
theorem direct_smooth_seed_cross_divisor {p j e u t m : ℕ} (form : p+1 = 2*3^j)
    (he : e = 4*u*t) (hj : j = u*m) (odd : Odd m) (hd : p ∣ 3^e+1) :
    p ∣ 2^(4*t)+1 := by
  have neg : (3 : ZMod p)^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have inv : (2 : ZMod p) * 3^j = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) form.symm
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, ZMod.natCast_self, zero_add] using h
  have cross : ((3 : ZMod p)^j)^(4*t) = -1 := by
    rw [←pow_mul, show j*(4*t)=e*m by rw [hj, he]; ring, pow_mul, neg, odd.neg_one_pow]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h := congrArg (fun x : ZMod p => x^(4*t)) inv
  rw [mul_pow, cross, one_pow] at h
  linear_combination -h

theorem direct_seed_index_data {s t e j : ℕ} (hs : 3 ≤ s) (ht : Odd t) (he : e = 2^s*t)
    (hj : 0 < j) (hp : (2*3^j-1).Prime) (hd : 2*3^j-1 ∣ 3^e+1) :
    2^(s-2) ∣ j ∧ Odd (j / 2^(s-2)) ∧ 2*3^j-1 ∣ 2^(4*t)+1 := by
  let p := 2*3^j-1
  have form : p+1 = 2*3^j := by
    have h : 0 < (3:ℕ)^j := Nat.pow_pos (by decide)
    dsimp [p]
    omega
  have big : 3 < p := by
    have h := Nat.le_self_pow hj.ne' 3
    omega
  have ht0 : t ≠ 0 := ht.pos.ne'
  have hepos : 0 < e := by rw [he]; positivity
  have factor : e = 4*2^(s-2)*t := by
    calc e = 2^(2+(s-2))*t := by rw [he]; congr 2; omega
         _ = 4*2^(s-2)*t := by rw [pow_add]; norm_num
  have even : Even e := even_iff_two_dvd.mpr (by
    rw [factor]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
  have hv : padicValNat 2 e = s := by
    rw [he, padicValNat.mul (by positivity) ht0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd
        (fun h => (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h)), add_zero]
  let : Fact p.Prime := ⟨hp⟩
  have cost := smooth_seed_exact_cost p j e big hj form even hepos hd
  obtain ⟨hu, ho⟩ := exact_cost_odd_quotient hs hj (cost.symm.trans hv)
  exact ⟨hu, ho, direct_smooth_seed_cross_divisor form factor (Nat.mul_div_cancel' hu).symm ho hd⟩

/-- Distinct primes divide the second seed with product at least 2^(sum of the indices + count). -/
theorem smooth_index_sum_le_second_seed {J : Finset ℕ} {t : ℕ} (ht : 0 < t)
    (hJ : ∀ j ∈ J, 0 < j ∧ (2 * 3^j - 1).Prime ∧ (2 * 3^j - 1) ∣ 2^(4*t) + 1) :
    (∑ j ∈ J, j) + J.card ≤ 4*t := by
  let p (j : ℕ) := 2 * 3^j - 1
  let B := 2^(4*t) + 1
  have hsub : J.image p ⊆ B.primeFactors := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(hJ j hj).2.1, (hJ j hj).2.2, Nat.succ_ne_zero _⟩
  have hinj : Set.InjOn p J := by
    intro x _ y _ h
    have hx := Nat.pow_pos (n := x) (by decide : 0 < 3)
    have hy := Nat.pow_pos (n := y) (by decide : 0 < 3)
    change 2 * 3^x - 1 = 2 * 3^y - 1 at h
    have eq : (3 : ℕ)^x = 3^y := by omega
    exact Nat.pow_right_injective (a := 3) (by decide) eq
  have hdiv := (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hsub).trans
    (Nat.prod_primeFactors_dvd B)
  rw [Finset.prod_image hinj] at hdiv
  have hbound := Nat.le_of_dvd (show 0 < B from Nat.succ_pos _) hdiv
  have hpowers : 2 ^ (∑ j ∈ J, (j+1)) ≤ B := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod' (g := p) ?_).trans hbound
    intro j hj
    have h3 := Nat.pow_lt_pow_left (by decide : 2 < 3) (hJ j hj).1.ne'
    dsimp [p]
    rw [pow_succ]
    omega
  rw [Finset.sum_add_distrib] at hpowers
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpowers
  by_contra! hbig
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4*t+1 ≤ (∑ j ∈ J,j)+J.card by omega)
  rw [pow_succ] at hle
  change 2^((∑ j ∈ J,j)+J.card) ≤ 2^(4*t)+1 at hpowers
  have hgt := Nat.one_lt_pow (show 4*t ≠ 0 by omega) (by decide : 1 < 2)
  omega

theorem cross_seed_square_budget {J : Finset ℕ} {t m : ℕ} (ht : 0 < t)
    (hJ : ∀ j ∈ J, 0 < j ∧ (2 * 3^j - 1).Prime ∧ (2 * 3^j - 1) ∣ 2^(4*t) + 1)
    (hd : ∀ j ∈ J, m ∣ j) (ho : ∀ j ∈ J, Odd (j/m)) :
    m * J.card^2 + J.card ≤ 4*t :=
  (Nat.add_le_add_right (square_leaf_budget hd ho (le_rfl : (∑ j ∈ J,j) ≤ ∑ j ∈ J,j)) _).trans
    (smooth_index_sum_le_second_seed ht hJ)

theorem cross_seed_card_le_three {J : Finset ℕ} {s t : ℕ} (hs : 2 ≤ s) (ht : 0 < t)
    (hsmall : t ≤ 2^s)
    (hJ : ∀ j ∈ J, 0 < j ∧ (2 * 3^j - 1).Prime ∧ (2 * 3^j - 1) ∣ 2^(4*t) + 1)
    (hd : ∀ j ∈ J, 2^(s-2) ∣ j) (ho : ∀ j ∈ J, Odd (j/2^(s-2))) :
    J.card ≤ 3 := by
  have hbound := cross_seed_square_budget ht hJ hd ho
  have hsform : 2^s = 2^(s-2)*4 := by
    conv_lhs => rw [show s = (s-2)+2 by omega, pow_add]
    rfl
  rw [hsform] at hsmall
  by_contra! h
  have hsq : 16 ≤ J.card^2 := Nat.pow_le_pow_left (show 4 ≤ J.card by omega) 2
  have hmul := Nat.mul_le_mul_left (2^(s-2)) hsq
  omega

theorem two_three_shape {m : ℕ} (hm : m ≠ 0)
    (hs : ∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = 3) :
    m = 2 ^ m.factorization 2 * 3 ^ m.factorization 3 := by
  have hsub : m.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro q hq
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hq
    simpa using hs q hpr hd
  calc
    m = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ q ∈ ({2,3} : Finset ℕ), q ^ m.factorization q := by
      apply Finset.prod_subset hsub
      intro q _ hq
      have hz : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      simp [hz]
    _ = _ := by simp

theorem even_seed_prime_shift_two {p e : ℕ} (prime : p.Prime)
    (hp : 3 < p) (he : Even e) (hd : p ∣ 3^e + 1) :
    (p+1).factorization 2 = 1 := by
  let : Fact p.Prime := ⟨prime⟩
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have neg : (3 : ZMod p)^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨i, hi⟩ := he
  let x := (3 : ZMod p)^i
  have square : x^2 = -1 := by
    dsimp [x]
    rwa [←pow_mul, show i*2=e by omega]
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2:ℕ) ≠ 0)] at square
    exact (neg_ne_zero.mpr one_ne_zero) square.symm
  have m : p % 4 = 1 := by
    by_contra h
    have hp3 : p % 4 = 3 := by omega
    have heq : p-1 = 2*((p-1)/2) := by omega
    have ho : Odd ((p-1)/2) := Nat.odd_iff.mpr (by omega)
    have hf := ZMod.pow_card_sub_one_eq_one hx
    rw [heq, pow_mul, square, ho.neg_one_pow] at hf
    have two : (2 : ZMod p) = 0 := by linear_combination -hf
    have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have lo := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1 ≠ 0)).mp
    (by omega : 2 ∣ p+1)
  have hi : ¬ 2 ≤ (p+1).factorization 2 := by
    intro hi
    have bad := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr hi
    change 4 ∣ p+1 at bad
    omega
  omega

theorem even_seed_smooth_terminal {p e : ℕ} (prime : p.Prime) (hp : 3 < p)
    (he : Even e) (hd : p ∣ 3^e+1)
    (smooth : p+1=2^(p+1).factorization 2*3^(p+1).factorization 3) :
    p+1 = 2*3^(p+1).factorization 3 := by
  rwa [even_seed_prime_shift_two prime hp he hd, pow_one] at smooth

/-- Bound all terminals after discarding the direct smooth divisors with small odd part. -/
theorem recover_terminal_count (T : Finset ℕ) (e L K : ℕ) (he : e ≠ 0)
    (prime : ∀ p ∈ T, p.Prime)
    (shape_on : ∀ p ∈ T, 3 ≤ e.factorization 2 → p ∣ 3^e+1 →
      p+1 = 2*3^(p+1).factorization 3)
    (budget : ∀ s t : ℕ, 3 ≤ s → Odd t → e = 2^s*t → t ≤ 2^s →
      ∀ J : Finset ℕ, (∀ j ∈ J, 0 < j ∧ (2*3^j-1).Prime ∧ (2*3^j-1) ∣ 3^e+1) →
      J.card ≤ K)
    (rest : (T.filter (fun p => ¬ (3 ≤ e.factorization 2 ∧
      ordCompl[2] e ≤ ordProj[2] e ∧ p ∣ 3^e+1))).card ≤ L) :
    T.card ≤ L+K := by
  let direct (p : ℕ) := 3 ≤ e.factorization 2 ∧ ordCompl[2] e ≤ ordProj[2] e ∧
    p ∣ 3^e+1
  let F := T.filter direct
  have small : F.card ≤ K := by
    by_cases hF : F.Nonempty
    · obtain ⟨p0,h0⟩ := hF
      obtain ⟨_, hs, ht, _⟩ := Finset.mem_filter.mp h0
      have odd : Odd (ordCompl[2] e) := Nat.not_even_iff_odd.mp
        (fun h => Nat.not_dvd_ordCompl Nat.prime_two he (even_iff_two_dvd.mp h))
      let idx (p : ℕ) := (p+1).factorization 3
      let J := F.image idx
      have shape {p : ℕ} (hp : p ∈ F) : p+1 = 2*3^(idx p) :=
        shape_on p (Finset.mem_filter.mp hp).1 hs (Finset.mem_filter.mp hp).2.2.2
      have bound := budget _ _ hs odd (Nat.ordProj_mul_ordCompl_eq_self e 2).symm ht J (by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hpT, _, _, hd⟩ := Finset.mem_filter.mp hp
        have form := shape hp
        have hpr := prime p hpT
        have positive : 0 < idx p := by
          by_contra! neg
          have hz : idx p = 0 := by omega
          rw [hz] at form
          have := hpr.two_le
          omega
        have eq : 2*3^(idx p)-1 = p := by omega
        exact ⟨positive, by rwa [eq], by rwa [eq]⟩)
      have card : J.card = F.card := Finset.card_image_of_injOn (by
        intro x hx y hy hxy
        have h := shape hx
        rw [show idx x = idx y from hxy, ← shape hy] at h
        omega)
      rwa [card] at bound
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]
  have total := Finset.card_filter_add_card_filter_not (s := T) direct
  change (T.filter (fun p => ¬direct p)).card ≤ L at rest
  change F.card + _ = T.card at total
  omega


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨L, leaves⟩ := h1
  obtain ⟨D, ranking⟩ := h2
  let C (n : ℕ) := (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧ 500 < n.factorization 3
  have structure_of : ∀ n, Erdos1052.IsUnitaryPerfect n → C n →
      let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
      (∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p = r) ∧
      (∀ p ∈ P, (∀ q ∈ P, ¬ q ∣ p+1) → 3 ≤ (n.factorization 3).factorization 2 →
        p ∣ 3^(n.factorization 3)+1 → p+1 = 2*3^(p+1).factorization 3) := by
    intro n h hc
    have hn0 := h.2.ne'
    have hiff := hc.1
    have he := hc.2
    have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
      intro r hr hr2 hr3
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
      have : ¬ 2 ≤ n.factorization r := fun hi =>
        hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hi⟩)
      omega
    have h3pf := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn0⟩
    obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by decide) hs
    intro P
    have f := facts hP prime_dvd_three_pow E
    constructor
    · intro q hq
      exact f.2.2.1 q (hP q hq).1 (hP q hq).2 (Finset.mem_filter.mp hq).2
    · intro p hp terminal hs2 hd
      have pr := (hP p hp).1
      have p2 := (hP p hp).2
      have p3 : p ≠ 3 := fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)
      have even := even_iff_two_dvd.mpr (Nat.dvd_of_factorization_pos
        (by omega : (n.factorization 3).factorization 2 ≠ 0))
      apply even_seed_smooth_terminal pr (by have := pr.two_le; omega) even hd
      apply two_three_shape (Nat.succ_ne_zero p)
      intro q hq hdiv
      by_cases h2 : q = 2
      · exact Or.inl h2
      by_cases h3 : q = 3
      · exact Or.inr h3
      exact False.elim (terminal q (f.1 q hq h2 (by simpa using h3) p hp hdiv) hdiv)
  obtain ⟨A, hA⟩ := valuation_bound_of_terminal_height Erdos1052.IsUnitaryPerfect C
    (padicValNat 2) (L+3) D OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors
    (fun n h hc => (structure_of n h hc).1)
    (fun n h hc => by
      let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
      let T := P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1)
      change T.card ≤ L+3
      refine recover_terminal_count T _ L 3 (by have := hc.2; omega) ?_ ?_ ?_ (leaves n h hc.1 hc.2)
      · intro p hp
        exact Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      · intro p hp
        obtain ⟨hpP, terminal⟩ := Finset.mem_filter.mp hp
        exact (structure_of n h hc).2 p hpP terminal
      · intro s t hs ht he hsmall J hJ
        have data (j : ℕ) (hj : j ∈ J) :=
          direct_seed_index_data hs ht he (hJ j hj).1 (hJ j hj).2.1 (hJ j hj).2.2
        exact cross_seed_card_le_three (by omega) ht.pos hsmall
          (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1, (data j hj).2.2⟩)
          (fun j hj => (data j hj).1) (fun j hj => (data j hj).2.1))
    (fun n h hc => ranking n h hc.1 hc.2)
  exact ⟨A, fun n h hi he _ _ => hA n h ⟨hi, he⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3
