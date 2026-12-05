import OMAStatements.S_oeis_a068540

-- Problem: A068540: Numbers k such that phi(k) = bigomega(k)*tau(k)^2.
-- Credit: @sobrien032

/-!
# The last term of OEIS A068540

Benoit Cloitre introduced the sequence, Amiram Eldar tabulated its 116 terms, and
Max Alekseyev confirmed completeness in the OEIS entry on October 19, 2025.

Local estimates on prime powers give 3^s ≤ 256 * s * 2^s for a solution with s prime
factors counted with multiplicity, so s ≤ 21. After removing the powers of 2 and 3,
each further prime power can only increase the ratio of the totient to the square of
the divisor count. This bounds the next prime at every node of a finite search.
The final induction puts every possible solution on a branch checked by the kernel.
-/

namespace A068540Bound

abbrev Good (p w j : ℕ) : Prop :=
  3 ^ (j + 1) * (j + 2) ^ 2 ≤ w * 2 ^ (j + 1) * p ^ j * (p - 1)

private lemma grow {p w j : ℕ} (hj : Good p w j)
    (h : 3 * (j + 3)^2 ≤ 2 * p * (j + 2)^2) : Good p w (j + 1) := by
  unfold Good at *
  calc
    _ = 3 ^ (j + 1) * (3 * (j + 3)^2) := by rw [pow_succ 3 (j+1)]; ring
    _ ≤ 3 ^ (j + 1) * (2 * p * (j + 2)^2) := Nat.mul_le_mul_left _ h
    _ = (3 ^ (j + 1) * (j + 2)^2) * (2 * p) := by ring
    _ ≤ (w * 2 ^ (j + 1) * p ^ j * (p - 1)) * (2 * p) := Nat.mul_le_mul_right _ hj
    _ = _ := by rw [pow_succ 2 (j+1), pow_succ p j]; ring

private lemma good2 (j : ℕ) : Good 2 32 j := by
  by_cases small : j < 5
  · interval_cases j <;> decide
  have h : 5 ≤ j := by omega
  clear small
  induction j, h using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    apply grow ih
    have hmul := Nat.mul_le_mul_right j hj
    ring_nf at hmul ⊢
    omega

private lemma good3 (j : ℕ) : Good 3 4 j := by
  rcases j with _ | j
  · decide
  induction j with
  | zero => decide
  | succ j ih => apply grow ih; ring_nf; omega

private lemma good5 (j : ℕ) : Good 5 2 j := by
  induction j with
  | zero => decide
  | succ j ih => apply grow ih; ring_nf; omega

private lemma good7 {p : ℕ} (hp : 7 ≤ p) (j : ℕ) : Good p 1 j := by
  induction j with
  | zero => unfold Good; simp; omega
  | succ j ih =>
    apply grow ih
    have h : 10 * (j + 2)^2 ≤ 2 * p * (j + 2)^2 :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (by ring_nf; omega) h

/-- The exceptional local weights have product at most 256. -/
def weight (p : ℕ) : ℕ := if p = 2 then 32 else if p = 3 then 4 else if p = 5 then 2 else 1

theorem good_prime {p : ℕ} (hp : p.Prime) (j : ℕ) : Good p (weight p) j := by
  rcases lt_or_ge p 7 with h | h
  · interval_cases p <;> first | simpa [weight] using good2 j | simpa [weight] using good3 j |
          simpa [weight] using good5 j | norm_num at hp
  · rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact good7 h j

theorem exp_cutoff (s : ℕ) (h : 3^s ≤ 256*s*2^s) : s ≤ 21 := by
  by_contra! hs
  have hs' : 22 ≤ s := by omega
  suffices key : ∀ t, 22 ≤ t → 256*t*2^t < 3^t from (not_lt_of_ge h) (key s hs')
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t, pow_succ 3 t]
    nlinarith [Nat.mul_le_mul_right (2^t) (show 2*(t+1) ≤ 3*t by omega)]

private lemma product_weights (s : Finset ℕ) : (∏ p ∈ s, weight p) ≤ 256 := by
  classical
  have he (p : ℕ) : weight p = (if p = 2 then 32 else 1) *
      (if p = 3 then 4 else 1) * (if p = 5 then 2 else 1) := by
    unfold weight
    split_ifs <;> omega
  simp only [he, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  split_ifs <;> decide

theorem omega_bound (n : ℕ) (hn : n ≠ 0)
    (hsol : n.totient = n.primeFactorsList.length * n.divisors.card ^ 2) :
    n.primeFactorsList.length ≤ 21 := by
  have hfac (p) (hp : p ∈ n.primeFactors) :
      3 ^ (n.factorization p) * (n.factorization p + 1)^2 ≤
      weight p * 2 ^ (n.factorization p) * (p ^ (n.factorization p - 1) * (p - 1)) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have hpos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have := good_prime prime (n.factorization p - 1)
    unfold Good at this
    have h1 : n.factorization p - 1 + 1 = n.factorization p := by omega
    have h2 : n.factorization p - 1 + 2 = n.factorization p + 1 := by omega
    simpa only [h1,h2,mul_assoc] using this
  have H := Finset.prod_le_prod' hfac
  have hs : (∑ p ∈ n.primeFactors, n.factorization p) = n.primeFactorsList.length :=
    (ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)).symm
  have hf : (∏ p ∈ n.primeFactors, (p^(n.factorization p - 1) * (p-1))) =
      n.totient := (Nat.totient_eq_prod_factorization hn).symm
  have ht := Nat.card_divisors hn
  have ht' : (∏ p ∈ n.primeFactors, (n.factorization p + 1)^2) = n.divisors.card^2 := by
    simp only [pow_two, Finset.prod_mul_distrib, ← ht]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs, ht'] at H
  have hf' : (∏ p ∈ n.primeFactors, p^(n.factorization p - 1)) *
      (∏ p ∈ n.primeFactors, (p-1)) = n.totient := by rwa [← Finset.prod_mul_distrib]
  have H' : 3^n.primeFactorsList.length * n.divisors.card^2 ≤
      256 * 2^n.primeFactorsList.length * n.totient := by
    calc
      _ ≤ _ := H
      _ = (∏ p ∈ n.primeFactors, weight p) * 2^n.primeFactorsList.length * n.totient := by rw [← hf']
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (product_weights _))
  rw [hsol] at H'
  apply exp_cutoff
  have hpos : 0 < n.divisors.card^2 := by
    have : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    positivity
  exact Nat.le_of_mul_le_mul_right (by convert H' using 1; ring) hpos

end A068540Bound

namespace A068540Cover

abbrev Block := ℕ × ℕ

def value : List Block → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * value xs

def tot : List Block → ℕ
  | [] => 1
  | (p, e) :: xs => (p ^ (e - 1) * (p - 1)) * tot xs

def divs : List Block → ℕ
  | [] => 1
  | (_, e) :: xs => (e + 1) * divs xs

def count : List Block → ℕ
  | [] => 0
  | (_, e) :: xs => e + count xs

def Valid (xs : List Block) : Prop :=
  ∀ pe ∈ xs, pe.1.Prime ∧ 5 ≤ pe.1 ∧ 0 < pe.2

def phi2 (a : ℕ) := if a = 0 then 1 else 2 ^ (a - 1)

def phi3 (b : ℕ) := if b = 0 then 1 else 2 * 3 ^ (b - 1)

private theorem extract_product (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) (hf : q ∉ s → f q = 1) :
    s.prod f = f q * (s.erase q).prod f := by
  by_cases h : q ∈ s
  · exact (Finset.mul_prod_erase s f h).symm
  · simp [hf h, Finset.erase_eq_of_notMem h]

private theorem extract_sum (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) (hf : q ∉ s → f q = 0) :
    s.sum f = f q + (s.erase q).sum f := by
  by_cases h : q ∈ s
  · exact (Finset.add_sum_erase s f h).symm
  · simp [hf h, Finset.erase_eq_of_notMem h]

private theorem small_products (s : Finset ℕ) (f : ℕ → ℕ)
    (h2 : 2 ∉ s → f 2 = 1) (h3 : 3 ∉ s → f 3 = 1) :
    s.prod f = (f 2 * f 3) * ((s.erase 2).erase 3).prod f := by
  calc
    _ = f 2 * (s.erase 2).prod f := extract_product s f 2 h2
    _ = f 2 * (f 3 * ((s.erase 2).erase 3).prod f) :=
      congrArg (f 2 * ·) (extract_product (s.erase 2) f 3 (by simpa using h3))
    _ = _ := (Nat.mul_assoc _ _ _).symm

private theorem small_sums (s : Finset ℕ) (f : ℕ → ℕ)
    (h2 : 2 ∉ s → f 2 = 0) (h3 : 3 ∉ s → f 3 = 0) :
    s.sum f = (f 2 + f 3) + ((s.erase 2).erase 3).sum f := by
  calc
    _ = f 2 + (s.erase 2).sum f := extract_sum s f 2 h2
    _ = f 2 + (f 3 + ((s.erase 2).erase 3).sum f) :=
      congrArg (f 2 + ·) (extract_sum (s.erase 2) f 3 (by simpa using h3))
    _ = _ := (Nat.add_assoc _ _ _).symm

private theorem map_blocks (ps : List ℕ) (e : ℕ → ℕ) :
    let xs := ps.map (fun p => (p, e p))
    value xs = (ps.map (fun p => p ^ e p)).prod ∧
    tot xs = (ps.map (fun p => p ^ (e p-1) * (p-1))).prod ∧
    divs xs = (ps.map (fun p => e p+1)).prod ∧
    count xs = (ps.map e).sum := by
  induction ps with
  | nil => simp [value, tot, divs, count]
  | cons p ps ih =>
    obtain ⟨hv, ht, hd, hc⟩ := ih
    simp [value, tot, divs, count, hv, ht, hd, hc]

private theorem phi2_pow (e : ℕ) : (2 ^ e).totient = phi2 e := by
  by_cases he : e = 0
  · simp [he, phi2]
  · simp [phi2, he, Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero he)]

private theorem phi3_pow (e : ℕ) : (3 ^ e).totient = phi3 e := by
  by_cases he : e = 0
  · simp [he, phi3]
  · simp [phi3, he, Nat.totient_prime_pow Nat.prime_three (Nat.pos_of_ne_zero he), Nat.mul_comm]

/-- Split off 2 and 3, retaining each larger prime once with its exact multiplicity. -/
theorem factor_input (n : ℕ) (hn : n ≠ 0) :
    ∃ (a b : ℕ) (xs : List Block), Valid xs ∧ xs.Pairwise (fun x y => x.1 < y.1) ∧
    n = (2^a*3^b)*value xs ∧
    n.totient = (phi2 a*phi3 b)*tot xs ∧
    n.divisors.card = ((a+1)*(b+1))*divs xs ∧
    n.primeFactorsList.length = (a+b)+count xs := by
  let e : ℕ → ℕ := n.factorization
  let s := n.primeFactors
  let t := (s.erase 2).erase 3
  let xs := t.sort.map fun p => (p, e p)
  have he_mem (p : ℕ) (h : p ∈ s) : 0 < e p :=
    (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h)
  have he_zero (p : ℕ) (h : p ∉ s) : e p = 0 :=
    Finsupp.notMem_support_iff.mp h
  have ht (p : ℕ) (h : p ∈ t) : p.Prime ∧ 5 ≤ p ∧ 0 < e p := by
    obtain ⟨h3, h2, hs⟩ := (show p ≠ 3 ∧ p ≠ 2 ∧ p ∈ s by simpa [t] using h)
    have hp := Nat.prime_of_mem_primeFactors hs
    refine ⟨hp, ?_, he_mem p hs⟩
    by_contra! h
    interval_cases p <;> norm_num at *
  have hprod (f : ℕ → ℕ) : (t.sort.map f).prod = t.prod f :=
    ((t.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (t.prod_map_toList f)
  have hsum (f : ℕ → ℕ) : (t.sort.map f).sum = t.sum f :=
    ((t.sort_perm_toList (· ≤ ·)).map f).sum_eq.trans (t.sum_map_toList f)
  have hmaps := map_blocks (t.sort (· ≤ ·)) e
  dsimp only at hmaps
  obtain ⟨hv, hf, hd, hc⟩ := hmaps
  rw [hprod] at hv hf hd
  rw [hsum] at hc
  refine ⟨e 2, e 3, xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pe h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ht p (by simpa using hp)
  · change (t.sort.map fun p => (p, e p)).Pairwise _
    rw [List.pairwise_map]
    exact t.sortedLT_sort.pairwise
  · rw [show value xs = _ from hv]
    calc
      n = s.prod (fun p => p ^ e p) := (Nat.prod_factorization_pow_eq_self hn).symm
      _ = _ := small_products s _ (by intro h; simp [he_zero 2 h]) (by intro h; simp [he_zero 3 h])
  · rw [show tot xs = _ from hf]
    have hφ : n.totient = s.prod (fun p => (p ^ e p).totient) :=
      Nat.multiplicative_factorization Nat.totient (@Nat.totient_mul) Nat.totient_one hn
    rw [hφ, small_products s _ (by intro h; simp [he_zero 2 h]) (by intro h; simp [he_zero 3 h]),
      phi2_pow, phi3_pow]
    apply congrArg ((phi2 (e 2) * phi3 (e 3)) * ·)
    apply Finset.prod_congr rfl
    intro p hp
    exact Nat.totient_prime_pow (ht p hp).1 (ht p hp).2.2
  · rw [show divs xs = _ from hd]
    calc
      _ = s.prod (fun p => e p+1) := Nat.card_divisors hn
      _ = _ := small_products s _ (by intro h; simp [he_zero 2 h]) (by intro h; simp [he_zero 3 h])
  · rw [show count xs = _ from hc]
    calc
      _ = s.sum e := ArithmeticFunction.cardFactors_eq_sum_factorization
      _ = _ := small_sums s e (he_zero 2) (he_zero 3)

private theorem square_le_four_pow {p : ℕ} (hp : 5 ≤ p) (j : ℕ) :
    (j + 2) ^ 2 ≤ 4 * p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (j + 1 + 2) ^ 2 ≤ (2 * (j + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 4 * (j + 2) ^ 2 := by ring
      _ ≤ 5 * (j + 2) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ p * (4 * p ^ j) := Nat.mul_le_mul hp ih
      _ = 4 * p ^ (j + 1) := by rw [pow_succ]; ring

private theorem square_le_four_predecessor_pow {p e : ℕ} (hp : 5 ≤ p) (he : 0 < e) :
    (e + 1) ^ 2 ≤ 4 * p ^ (e - 1) := by
  cases e with
  | zero => omega
  | succ j => simpa using square_le_four_pow hp j

private theorem block_divisor_bound {p e : ℕ} (hp : 5 ≤ p) (he : 0 < e) :
    (e + 1) ^ 2 ≤ p ^ (e - 1) * (p - 1) := by
  calc
    (e + 1) ^ 2 ≤ 4 * p ^ (e - 1) := square_le_four_predecessor_pow hp he
    _ = p ^ (e - 1) * 4 := Nat.mul_comm _ _
    _ ≤ p ^ (e - 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)

private theorem divisor_product_pos (xs : List Block) : 0 < divs xs := by
  induction xs with
  | nil => simp [divs]
  | cons b xs ih =>
    change 0 < (b.2 + 1) * divs xs
    exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem divisor_product_bound {xs : List Block} (hv : Valid xs) :
    divs xs ^ 2 ≤ tot xs := by
  induction xs with
  | nil => simp [divs, tot]
  | cons b xs ih =>
    have hb := hv b (by simp)
    have ht : Valid xs := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    change ((b.2 + 1) * divs xs) ^ 2 ≤ (b.1 ^ (b.2 - 1) * (b.1 - 1)) * tot xs
    rw [mul_pow]
    exact Nat.mul_le_mul (block_divisor_bound hb.2.1 hb.2.2) (ih ht)

theorem prefix_bound {xs : List Block} {phi tau : ℕ} (hv : Valid xs)
    (h : phi * tot xs ≤ 21 * (tau * divs xs) ^ 2) : phi ≤ 21 * tau ^ 2 := by
  refine Nat.le_of_mul_le_mul_right (c := divs xs ^ 2) ?_ (Nat.pow_pos (divisor_product_pos xs))
  calc
    phi * divs xs ^ 2 ≤ phi * tot xs := Nat.mul_le_mul_left _ (divisor_product_bound hv)
    _ ≤ 21 * (tau * divs xs) ^ 2 := h
    _ = 21 * tau ^ 2 * divs xs ^ 2 := by ring

/-- An extension satisfying the totient bound forces its next prime into the search interval. -/
theorem first_bound {p e phi tau : ℕ} {xs : List Block} (hv : Valid ((p, e) :: xs))
    (hpos : 0 < phi) (h : phi * tot ((p, e) :: xs) ≤ 21 * (tau * divs ((p, e) :: xs)) ^ 2) :
    p ≤ 1 + 84 * tau ^ 2 / phi := by
  have hp := hv (p, e) (by simp)
  have ht : Valid xs := fun a ha => hv a (List.mem_cons_of_mem _ ha)
  change phi * ((p ^ (e - 1) * (p - 1)) * tot xs) ≤ 21 * (tau * ((e + 1) * divs xs)) ^ 2 at h
  have hpre : phi * (p ^ (e - 1) * (p - 1)) ≤ 21 * (tau * (e + 1)) ^ 2 := by
    apply prefix_bound ht
    simpa only [Nat.mul_assoc] using h
  have hmul : (p - 1) * phi ≤ 84 * tau ^ 2 := by
    refine Nat.le_of_mul_le_mul_right (c := (e + 1) ^ 2) ?_ (by positivity)
    calc
      ((p - 1) * phi) * (e + 1) ^ 2 = (phi * (p - 1)) * (e + 1) ^ 2 := by ring
      _ ≤ (phi * (p - 1)) * (4 * p ^ (e - 1)) :=
        Nat.mul_le_mul_left _ (square_le_four_predecessor_pow hp.2.1 hp.2.2)
      _ = 4 * (phi * (p ^ (e - 1) * (p - 1))) := by ring
      _ ≤ 4 * (21 * (tau * (e + 1)) ^ 2) := Nat.mul_le_mul_left 4 hpre
      _ = 84 * tau ^ 2 * (e + 1) ^ 2 := by ring
  have hdiv := (Nat.le_div_iff_mul_le hpos).2 hmul
  omega

def pointGood (n phi tau omega : ℕ) : Bool :=
  decide (n ≤ 14137200 ∨ phi ≠ omega * tau ^ 2)

def nextPrimes (lo hi : ℕ) : List ℕ :=
  (List.range' (lo + 1) (hi - lo)).filter fun p => decide p.Prime

/-- Check this prefix, then choose a larger prime and every exponent still in budget. -/
def checkTree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, phi, tau, omega, _ => pointGood n phi tau omega
  | fuel + 1, n, phi, tau, omega, lo =>
    if 21 * tau^2 < phi then true else
      pointGood n phi tau omega &&
        (nextPrimes lo (1 + 84 * tau^2 / phi)).all fun p =>
          (List.range' 1 (21 - omega)).all fun e =>
            checkTree fuel (n * p^e) (phi * (p ^ (e - 1) * (p - 1)))
              (tau * (e + 1)) (omega + e) p

def checks : Bool :=
  (List.range 22).all fun a =>
    (List.range (22 - a)).all fun b =>
      checkTree (21 - (a + b)) (2^a * 3^b) (phi2 a * phi3 b)
        ((a + 1) * (b + 1)) (a + b) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem all_checked : checks = true := by decide +kernel

private theorem mem_nextPrimes {p lo hi : ℕ} (hp : p.Prime) (hl : lo < p) (hu : p ≤ hi) :
    p ∈ nextPrimes lo hi := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, by simpa using hp⟩

/-- Induct down the sorted factorization of any solution to follow a branch of the checked tree. -/
private theorem tree_covers (xs : List Block) :
    ∀ fuel n phi tau omega lo : ℕ,
    checkTree fuel n phi tau omega lo = true → 0 < phi → Valid xs →
    xs.Pairwise (fun x y => x.1 < y.1) → (∀ x ∈ xs, lo < x.1) →
    count xs ≤ fuel → omega + count xs ≤ 21 →
    phi * tot xs = (omega + count xs) * (tau * divs xs)^2 →
    n * value xs ≤ 14137200 := by
  induction xs with
  | nil =>
    intro fuel n phi tau omega lo ok _ _ _ _ _ hsum heq
    have heq' : phi = omega * tau^2 := by simpa [tot, divs, count] using heq
    have homega : omega ≤ 21 := by simpa [count] using hsum
    have hpre : phi ≤ 21 * tau^2 := heq'.le.trans (Nat.mul_le_mul_right _ homega)
    have hh : pointGood n phi tau omega = true := by
      cases fuel with
      | zero => exact ok
      | succ fuel =>
        rw [checkTree, if_neg (by omega)] at ok
        exact (Bool.and_eq_true_iff.mp ok).1
    have hor : n ≤ 14137200 ∨ phi ≠ omega * tau^2 := of_decide_eq_true hh
    simpa [value] using hor.resolve_right (fun h => h heq')
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    intro fuel n phi tau omega lo ok pos hv hs hlow hf hsum heq
    obtain ⟨hp, hp5, hepos⟩ := hv (p,e) (List.mem_cons_self ..)
    change p.Prime at hp
    change 5 ≤ p at hp5
    change 0 < e at hepos
    have ht : Valid xs := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hlt : lo < p := hlow (p,e) (List.mem_cons_self ..)
    have he : e ≤ 21 - omega := by simp only [count] at hsum; omega
    have hkeep : phi * tot ((p,e)::xs) ≤ 21 * (tau * divs ((p,e)::xs))^2 :=
      heq.le.trans (Nat.mul_le_mul_right _ hsum)
    have hpre := prefix_bound hv hkeep
    have hmax := first_bound hv pos hkeep
    cases fuel with
    | zero => simp only [count] at hf; omega
    | succ fuel =>
      rw [checkTree, if_neg (by omega)] at ok
      have hall := (Bool.and_eq_true_iff.mp ok).2
      have hprime := List.all_eq_true.mp hall p (mem_nextPrimes hp hlt hmax)
      have hep : e ∈ List.range' 1 (21 - omega) := List.mem_range'_1.mpr ⟨hepos, by omega⟩
      have hchild := List.all_eq_true.mp hprime e hep
      have nextpos : 0 < phi * (p ^ (e - 1) * (p - 1)) := by
        have : 0 < p - 1 := by omega
        have : 0 < p := by omega
        positivity
      have remaining : count xs ≤ fuel := by simp only [count] at hf; omega
      have total : omega + e + count xs ≤ 21 := by simpa only [count, Nat.add_assoc] using hsum
      have finalEq : phi * (p ^ (e - 1) * (p - 1)) * tot xs =
          (omega + e + count xs) * (tau * (e + 1) * divs xs)^2 := by
        simpa only [tot, divs, count, Nat.mul_assoc, Nat.add_assoc] using heq
      have result := ih fuel (n * p^e) (phi * (p ^ (e - 1) * (p - 1)))
        (tau * (e + 1)) (omega + e) p hchild nextpos ht
        (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp hs).1 remaining total finalEq
      simpa only [value, Nat.mul_assoc] using result

theorem checked_root (a b : ℕ) (xs : List Block) (hv : Valid xs)
    (hs : xs.Pairwise (fun x y => x.1 < y.1))
    (hcount : a + b + count xs ≤ 21)
    (heq : phi2 a * phi3 b * tot xs =
      (a + b + count xs) * (((a + 1) * (b + 1)) * divs xs)^2) :
    (2^a * 3^b) * value xs ≤ 14137200 := by
  have houter := List.all_eq_true.mp all_checked a (List.mem_range.mpr (by omega))
  have inner := List.all_eq_true.mp houter b (List.mem_range.mpr (by omega))
  have hp2 : 0 < phi2 a := by unfold phi2; split <;> positivity
  have hp3 : 0 < phi3 b := by unfold phi3; split <;> positivity
  apply tree_covers xs (21 - (a + b)) (2^a * 3^b) (phi2 a * phi3 b)
    ((a + 1) * (b + 1)) (a + b) 4 inner (Nat.mul_pos hp2 hp3) hv hs
  · intro x hx
    have := (hv x hx).2.1
    omega
  · omega
  · exact hcount
  · exact heq

end A068540Cover

theorem OMA.solution : type_of% @OMA.S_oeis_a068540.main := by
  intro k hk heq
  change k.totient = k.primeFactorsList.length * k.divisors.card ^ 2 at heq
  have hne : k ≠ 0 := by omega
  have hcount := A068540Bound.omega_bound k hne heq
  obtain ⟨a, b, xs, hvalid, hsorted, hvalue, hphi, hdivisors, homega⟩ :=
    A068540Cover.factor_input k hne
  rw [homega] at hcount
  rw [hphi, hdivisors, homega] at heq
  have hlimit := A068540Cover.checked_root a b xs hvalid hsorted hcount heq
  exact (not_le_of_gt hk) (hvalue.trans_le hlimit)
