import OMAStatements.S_oeis_a392505

-- Reduction oeis-a392505.R1 of A392505: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest unused number such that a(n) shares a factor with a(n-1) while rad(a(n)*a(n-1)
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 of OEIS A392505 (EKG-like sequence with distinct adjacent radicals)

`main` proves `MapsTo` and `InjOn` outright and the even half of `SurjOn` from `H1`:

* exchange: an unused number with the same prime divisors as the chosen term passes the same
  eligibility test (gcd and radical depend only on prime divisors), so it is not smaller;
* launch: the first multiple of a new prime `q` is `q * minFac (previous term)`, hence `2 * q`
  after an even term;
* if an even `m` never occurs, then right after a launch `2 * q` (with `q > m`) the number `m`
  is eligible (its radical with `2 * q` contains `q`, and the only earlier radical containing `q`
  is that of the pair (previous term, `2 * q`)), unless the previous term has the prime divisors
  of `m`; either way a term at most `m` occurs late, which happens only finitely often.

`H1`: infinitely many primes enter the sequence right after an even term (observed for every
prime above 50 in the first 20000 terms).
`H2`: every odd number occurs.
-/

namespace OMA.R_oeis_a392505_R1

open OMA.S_oeis_a392505

/-- Infinitely many primes `q` enter the sequence right after an even term: `a n` is even,
`q` divides `a (n + 1)` and no earlier term. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ q n : ℕ, N ≤ q ∧ q.Prime ∧ 2 ∣ a n ∧ q ∣ a (n + 1) ∧ ∀ i ≤ n, ¬q ∣ a i

/-- Every odd number occurs in the sequence. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

lemma next_spec (l : List ℕ) (hl : 1 < l.headD 0) :
    0 < «next» l ∧ «next» l ∉ l ∧ 1 < Nat.gcd («next» l) (l.headD 0) ∧
      rad («next» l * l.headD 0) ∉ pastRads l := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    rad (m * l.headD 0) ∉ pastRads l})
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (l.sum + (pastRads l).sum + 1)
  let h := l.headD 0
  have hh : 0 < h := by dsimp [h]; omega
  have hpM : p ≤ p*h := Nat.le_mul_of_pos_right _ hh
  refine ⟨p*h, Nat.mul_pos hp.pos hh, ?_, ?_, ?_⟩
  · intro hm
    have hs := List.le_sum_of_mem hm
    omega
  · simpa [h] using hl
  · have hmem : p ∈ (p*h*h).primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_mul_of_dvd_left (dvd_mul_right p h) h, (Nat.mul_pos (Nat.mul_pos hp.pos hh) hh).ne'⟩
    have hrad : p ∣ rad (p*h*h) := Finset.dvd_prod_of_mem id hmem
    have hpos : 0 < rad (p*h*h) := Finset.prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors hq).pos)
    have hle := Nat.le_of_dvd hpos hrad
    intro hm
    have hs := List.le_sum_of_mem hm
    change rad (p*h*h) ≤ _ at hs
    omega

lemma next_min {l : List ℕ} {m : ℕ} (hm : 0 < m) (hfresh : m ∉ l)
    (hgcd : 1 < Nat.gcd m (l.headD 0)) (hrad : rad (m*l.headD 0) ∉ pastRads l) :
    «next» l ≤ m :=
  Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    rad (m * l.headD 0) ∉ pastRads l}) ⟨hm,hfresh,hgcd,hrad⟩

lemma head_terms_gt_one (n : ℕ) : 1 < (terms n).headD 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hpos,_,hgcd,_⟩ := next_spec _ ih
    exact hgcd.trans_le (Nat.gcd_le_left _ hpos)

lemma terms_next_spec (n : ℕ) : 0 < «next» (terms n) ∧ «next» (terms n) ∉ terms n ∧
    1 < Nat.gcd («next» (terms n)) ((terms n).headD 0) ∧
    rad («next» (terms n) * (terms n).headD 0) ∉ pastRads (terms n) :=
  next_spec _ (head_terms_gt_one n)

lemma pastRads_cons {l : List ℕ} (h : l ≠ []) (m : ℕ) :
    pastRads (m::l) = rad (m * l.headD 0) :: pastRads l := by
  cases l with
  | nil => contradiction
  | cons a b => rfl

lemma terms_length (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma a_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  unfold a
  rw [List.getD_eq_getElem _ _ (by simp [terms_length]), List.getElem_reverse]
  cases k with
  | zero => rfl
  | succ k => simp [terms, terms_length]

lemma a_next (k : ℕ) : a (k+3) = «next» (terms k) := by rw [a_head (k+1)]; rfl

lemma mem_terms_iff (k m : ℕ) : m ∈ terms k ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ k+2 ∧ a n = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨n,hn,hn',he⟩
      interval_cases n <;> simp_all [show a 1 = 1 from rfl, show a 2 = 2 from rfl]
  | succ k ih =>
    rw [terms, List.mem_cons, ← a_next, ih]
    constructor
    · rintro (he | ⟨n, hn, hnk, he⟩)
      · exact ⟨k+3, by omega, le_rfl, he.symm⟩
      · exact ⟨n,hn,by omega,he⟩
    · rintro ⟨n,hn,hnk,he⟩
      by_cases h : n ≤ k+2
      · exact Or.inr ⟨n, hn, h, he⟩
      · have := show n = k+3 by omega
        exact Or.inl (this ▸ he.symm)

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rcases n with _ | _ | _ | k
  · omega
  · exact Nat.one_pos
  · exact Nat.zero_lt_succ _
  · rw [a_next]
    exact (terms_next_spec k).1

lemma a_mapsTo : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  fun n hn => a_pos n hn

lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have hd (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    rcases j with _ | _ | _ | k
    · omega
    · omega
    · have : i = 1 := by omega
      subst i
      exact (by decide : 1 ≠ 2)
    · rw [a_next]
      intro he
      exact (terms_next_spec k).2.1 ((mem_terms_iff k _).mpr ⟨i,hi,by omega,he⟩)
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hd i j hi h he)
  · exact h
  · exact False.elim (hd j i hj h he.symm)

lemma a_escapes (m : ℕ) : ∃ B : ℕ, ∀ k ≥ B, m < a (k+3) := by
  have hinj : Function.Injective (fun k : ℕ => a (k+3)) := by
    intro i j he
    have := a_injOn (show 1 ≤ i+3 by omega) (show 1 ≤ j+3 by omega) he
    omega
  exact Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hinj.nat_tendsto_atTop) (m+1))

lemma prime_dvd_rad_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ rad n ↔ p ∣ n := by
  constructor
  · exact fun h => h.trans (Nat.prod_primeFactors_dvd n)
  · intro h
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩)

lemma not_dvd_past {q : ℕ} (hq : q.Prime) {l : List ℕ} (hf : ∀ x ∈ l, ¬q ∣ x)
    {s : ℕ} (hs : s ∈ pastRads l) : ¬q ∣ s := by
  induction l with
  | nil => simp [pastRads] at hs
  | cons x xs ih =>
    cases xs with
    | nil => simp [pastRads] at hs
    | cons y ys =>
      rw [pastRads_cons (List.cons_ne_nil _ _)] at hs
      rcases List.mem_cons.mp hs with rfl | h
      · intro hd
        have hd' := hd.trans (Nat.prod_primeFactors_dvd (x*y))
        rcases hq.dvd_mul.mp hd' with h | h
        · exact hf x (by simp) h
        · exact hf y (by simp) h
      · exact ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) h

lemma fresh_prime_competitor {l : List ℕ} {q : ℕ} (hh : 1 < l.headD 0)
    (hq : q.Prime) (hf : ∀ x ∈ l, ¬q ∣ x) :
    «next» l ≤ q * (l.headD 0).minFac := by
  let d := (l.headD 0).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdv : d ∣ l.headD 0 := Nat.minFac_dvd _
  have hqd : 0 < q*d := Nat.mul_pos hq.pos hd.pos
  change «next» l ≤ q*d
  apply next_min hqd
  · intro hx
    exact hf _ hx (dvd_mul_right ..)
  · exact hd.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hqd)
      (Nat.dvd_gcd (dvd_mul_left ..) hdv))
  · intro hmem
    apply not_dvd_past hq hf hmem
    exact (prime_dvd_rad_iff hq (Nat.mul_ne_zero hqd.ne' (by omega))).mpr
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

lemma first_prime_launch {l : List ℕ} {q : ℕ} (hh : 1 < l.headD 0) (hq : q.Prime)
    (hf : ∀ x ∈ l, ¬q ∣ x) (hy : q ∣ «next» l) :
    «next» l = q * (l.headD 0).minFac := by
  have hhead : l.headD 0 ∈ l := by cases l <;> simp_all
  have hspec := next_spec l hh
  let g := («next» l).gcd (l.headD 0)
  let r := g.minFac
  have hr : r.Prime := Nat.minFac_prime (by dsimp [g]; omega)
  have hrv : r ∣ l.headD 0 := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right ..)
  have hry : r ∣ «next» l := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left ..)
  have hne : q ≠ r := fun he => hf _ hhead (he ▸ hrv)
  have hcop := (Nat.coprime_primes hq hr).mpr hne
  have hprod := hcop.mul_dvd_of_dvd_of_dvd hy hry
  have hrge := Nat.minFac_le_of_dvd hr.two_le hrv
  apply le_antisymm (fresh_prime_competitor hh hq hf)
  exact (Nat.mul_le_mul_left q hrge).trans (Nat.le_of_dvd hspec.1 hprod)

lemma smaller_prime_before_launch {l : List ℕ} {p q : ℕ} (hh : 1 < l.headD 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqf : ∀ x ∈ l, ¬q ∣ x)
    (hy : q ∣ «next» l) : ∃ x ∈ l, p ∣ x := by
  by_contra! hf
  have hu := fresh_prime_competitor hh hp hf
  rw [first_prime_launch hh hq hqf hy] at hu
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right hpq (Nat.minFac_pos _))) hu

lemma rad_eq_of_same_primes {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y)) : rad x = rad y := by
  unfold rad
  congr 1
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact ⟨hp, (h p hp).mp hd, hy⟩
  · rintro ⟨hp, hd, -⟩
    exact ⟨hp, (h p hp).mpr hd, hx⟩

lemma one_lt_gcd_of_prime {x h p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hpx : p ∣ x)
    (hph : p ∣ h) : 1 < Nat.gcd x h :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx))
    (Nat.dvd_gcd hpx hph))

lemma exists_prime_of_one_lt_gcd {x h : ℕ} (hg : 1 < Nat.gcd x h) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ h :=
  ⟨(Nat.gcd x h).minFac, Nat.minFac_prime (by omega),
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩

/-- Numbers with the same prime divisors are interchangeable for the eligibility test, so the
chosen term is at most every unused number with its prime divisors. -/
lemma next_le_of_same_primes (k : ℕ) {x : ℕ} (hx : 0 < x) (hfresh : x ∉ terms k)
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ «next» (terms k))) :
    «next» (terms k) ≤ x := by
  obtain ⟨hpos, -, hgcd, hrad⟩ := terms_next_spec k
  have hh : 0 < (terms k).headD 0 := (head_terms_gt_one k).trans' Nat.one_pos
  apply next_min hx hfresh
  · obtain ⟨p, hp, hpy, hph⟩ := exists_prime_of_one_lt_gcd hgcd
    exact one_lt_gcd_of_prime hx.ne' hp ((hsame p hp).mpr hpy) hph
  · have he : rad (x * (terms k).headD 0) = rad («next» (terms k) * (terms k).headD 0) := by
      apply rad_eq_of_same_primes (Nat.mul_ne_zero hx.ne' hh.ne')
        (Nat.mul_ne_zero hpos.ne' hh.ne')
      intro p hp
      rw [hp.dvd_mul, hp.dvd_mul, hsame p hp]
    rw [he]
    exact hrad

/-- A prime entering right after an even term enters as twice itself. -/
lemma launch_after_even {k q : ℕ} (hq : q.Prime) (h2 : 2 ∣ (terms k).headD 0)
    (hf : ∀ x ∈ terms k, ¬q ∣ x) (hy : q ∣ «next» (terms k)) :
    «next» (terms k) = 2 * q := by
  rw [first_prime_launch (head_terms_gt_one k) hq hf hy,
    (Nat.minFac_eq_two_iff _).mpr h2, mul_comm]

lemma terms_ne_nil (k : ℕ) : terms k ≠ [] := by
  cases k <;> simp [terms]

lemma not_mem_terms_of_missing {m : ℕ} (hmiss : ∀ n : ℕ, 1 ≤ n → a n ≠ m) (k : ℕ) :
    m ∉ terms k := by
  intro hm
  obtain ⟨n, hn, -, he⟩ := (mem_terms_iff k m).mp hm
  exact hmiss n hn he

lemma same_primes_of_rad_eq {m q h : ℕ} (hm : 0 < m) (hh : 0 < h) (hq : q.Prime)
    (hqm : ¬q ∣ m) (hqh : ¬q ∣ h) (h2m : 2 ∣ m) (h2h : 2 ∣ h)
    (hr : rad (m * (2 * q)) = rad (2 * q * h)) :
    ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ h) := by
  intro p hp
  have h2q : 2 * q ≠ 0 := Nat.mul_ne_zero two_ne_zero hq.ne_zero
  have key : p ∣ m * (2 * q) ↔ p ∣ 2 * q * h := by
    rw [← prime_dvd_rad_iff hp (Nat.mul_ne_zero hm.ne' h2q), hr,
      prime_dvd_rad_iff hp (Nat.mul_ne_zero h2q hh.ne')]
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨fun _ => h2h, fun _ => h2m⟩
  by_cases hpq : p = q
  · subst hpq
    exact ⟨fun h' => absurd h' hqm, fun h' => absurd h' hqh⟩
  have hn2 : ¬p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hnq : ¬p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hn2q : ¬p ∣ 2 * q := by
    rw [hp.dvd_mul]
    rintro (hd | hd)
    · exact hn2 hd
    · exact hnq hd
  have k1 : p ∣ m * (2 * q) ↔ p ∣ m := by
    rw [hp.dvd_mul]
    exact ⟨fun h' => h'.resolve_right hn2q, Or.inl⟩
  have k2 : p ∣ 2 * q * h ↔ p ∣ h := by
    rw [hp.dvd_mul]
    exact ⟨fun h' => h'.resolve_left hn2q, Or.inr⟩
  exact k1.symm.trans (key.trans k2)

/-- Every even number occurs, granted infinitely many primes entering after an even term. -/
lemma even_case (h1 : H1) (m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  by_contra! hmiss
  obtain ⟨B, hB⟩ := a_escapes m
  obtain ⟨q, n, hqN, hq, h2n, hqn, hfresh⟩ :=
    h1 (∑ i ∈ Finset.range (B + 5), a i + m + 1)
  -- the launch index is late
  have hlate : B + 4 ≤ n := by
    by_contra! hsmall
    have hle : a (n + 1) ≤ ∑ i ∈ Finset.range (B + 5), a i :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hqle : q ≤ a (n + 1) := Nat.le_of_dvd (a_pos _ (by omega)) hqn
    omega
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  -- the terms before the launch avoid q
  have hf : ∀ x ∈ terms (j + 1), ¬q ∣ x := by
    intro x hx
    obtain ⟨i, -, hi, rfl⟩ := (mem_terms_iff (j + 1) x).mp hx
    exact hfresh i (by omega)
  have hhead : (terms (j + 1)).headD 0 = a (j + 3) := (a_head (j + 1)).symm
  have hlaunch : «next» (terms (j + 1)) = 2 * q := by
    apply launch_after_even hq (by rw [hhead]; exact h2n) hf
    rw [← a_next]
    exact hqn
  have hqm : ¬q ∣ m := fun hd => by
    have := Nat.le_of_dvd hm hd
    omega
  have hqh : ¬q ∣ a (j + 3) := hfresh (j + 3) le_rfl
  have hpos3 : 0 < a (j + 3) := a_pos _ (by omega)
  by_cases hr : rad (m * (2 * q)) = rad (2 * q * a (j + 3))
  · -- the predecessor has the prime divisors of m, so it is at most m
    have hsame := same_primes_of_rad_eq hm hpos3 hq hqm hqh he h2n hr
    have hle : «next» (terms j) ≤ m := by
      apply next_le_of_same_primes j hm (not_mem_terms_of_missing hmiss j)
      intro p hp
      rw [← a_next]
      exact hsame p hp
    rw [← a_next] at hle
    have := hB j (by omega)
    omega
  · -- m is eligible right after the launch 2q
    have hle : «next» (terms (j + 2)) ≤ m := by
      apply next_min hm (not_mem_terms_of_missing hmiss (j + 2))
      · change 1 < Nat.gcd m («next» (terms (j + 1)))
        rw [hlaunch]
        exact one_lt_gcd_of_prime hm.ne' Nat.prime_two he (dvd_mul_right 2 q)
      · change rad (m * «next» (terms (j + 1))) ∉ pastRads («next» (terms (j + 1)) :: terms (j + 1))
        rw [pastRads_cons (terms_ne_nil (j + 1)), hlaunch, hhead]
        intro hmem
        rcases List.mem_cons.mp hmem with h' | h'
        · exact hr h'
        · apply not_dvd_past hq hf h'
          exact (prime_dvd_rad_iff hq (Nat.mul_ne_zero hm.ne'
            (Nat.mul_ne_zero two_ne_zero hq.ne_zero))).mpr
            (dvd_mul_of_dvd_right (dvd_mul_left q 2) m)
    rw [← a_next] at hle
    have := hB (j + 2) (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392505.main := by
  intro h1 h2
  refine ⟨a_mapsTo, a_injOn, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨n, hn, h⟩ := even_case h1 m (by omega) (even_iff_two_dvd.mp he)
    exact ⟨n, hn, h⟩
  · obtain ⟨n, hn, h⟩ := h2 m ho
    exact ⟨n, hn, h⟩

end OMA.R_oeis_a392505_R1
