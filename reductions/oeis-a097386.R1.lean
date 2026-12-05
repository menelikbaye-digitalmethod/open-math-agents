import OMAStatements.S_oeis_a097386

-- Reduction oeis-a097386.R1 of A097386: Numbers n such that (largest digit of n)^(smallest digit of n) + n is prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A097386: the exact decimal classification, and the three residual prime families

For `x : ℕ` let `g x = maxDigit x ^ minDigit x + x` (the target's `f`).  If `n > 0` and both `g n`
and `g (n+1)` are prime, then `n` ends in digit `0`, say `n = 10 * q` with `q > 0`; every digit of
`q` is nonzero, `maxDigit q` is one of `2`, `6`, `8`, and both `10 * q + 1` and
`10 * q + 1 + maxDigit q` are prime.  Conversely these conditions give the two primes.

The only nontrivial input is a finite table over the digit extremum `(a, b)` of `q` and the last
digit `d` of `n`: primality forces the two "residues modulo 2 and 5" tests
`admissible (max a d ^ min b d + d)` and `admissible (max a (d+1) ^ min b (d+1) + d + 1)`, and the
table shows this leaves only `d = 0`, `b > 0` and `a ∈ {2, 6, 8}`.

So the conjecture splits into the three independent prime-pair families
`H1`, `H2`, `H3` below (largest digit of the prefix equal to 2, 6, 8).  Each one alone implies the
target; together they are exactly the target by the classification proved here.
-/

namespace OMA.R_oeis_a097386_R1

open OMA.S_oeis_a097386

/-- The additive offset in `g (10 * q + d)`, given `maxDigit q = a` and `minDigit q = b`. -/
private def offset (a b d : ℕ) : ℕ := max a d ^ min b d + d

/-- The two residue tests satisfied by a prime larger than 5: odd and not divisible by 5. -/
private abbrev admissible (x : ℕ) : Prop := x % 2 = 1 ∧ x % 5 ≠ 0

private lemma foldl_max_seed (ds : List ℕ) (c : ℕ) :
    ds.foldl max c = max c (ds.foldl max 0) := by
  induction ds generalizing c with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih (max c d)]
    rw [List.foldl_cons, max_eq_right (Nat.zero_le d), ih d]
    exact max_assoc c d (ds.foldl max 0)

private lemma foldl_min_seed (ds : List ℕ) (h9 : ∀ d ∈ ds, d ≤ 9) (c : ℕ) (hc : c ≤ 9) :
    ds.foldl min c = min c (ds.foldl min 9) := by
  induction ds generalizing c with
  | nil => simp [min_eq_left hc]
  | cons d ds ih =>
    have h9' : ∀ x ∈ ds, x ≤ 9 := fun x hx => h9 x (List.mem_cons_of_mem d hx)
    rw [List.foldl_cons, ih h9' (min c d) (le_trans (min_le_left c d) hc)]
    rw [List.foldl_cons, min_eq_right (h9 d List.mem_cons_self), ih h9' d (h9 d List.mem_cons_self)]
    exact min_assoc c d (ds.foldl min 9)

private lemma foldl_max_lt (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) (c : ℕ) (hc : c < 10) :
    ds.foldl max c < 10 := by
  induction ds generalizing c with
  | nil => exact hc
  | cons d ds ih =>
    rw [List.foldl_cons]
    exact ih (fun x hx => h x (List.mem_cons_of_mem d hx)) (max c d)
      (max_lt hc (h d List.mem_cons_self))

private lemma foldl_min_lt (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) (c : ℕ) (hc : c < 10) :
    ds.foldl min c < 10 := by
  induction ds generalizing c with
  | nil => exact hc
  | cons d ds ih =>
    rw [List.foldl_cons]
    exact ih (fun x hx => h x (List.mem_cons_of_mem d hx)) (min c d)
      (lt_of_le_of_lt (min_le_left c d) hc)

private lemma digits_lt (q : ℕ) : ∀ d ∈ Nat.digits 10 q, d < 10 :=
  fun d hd => Nat.digits_lt_base (by decide) hd

private lemma maxDigit_lt (q : ℕ) : maxDigit q < 10 :=
  foldl_max_lt (Nat.digits 10 q) (digits_lt q) 0 (by decide)

private lemma minDigit_lt (q : ℕ) : minDigit q < 10 :=
  foldl_min_lt (Nat.digits 10 q) (digits_lt q) 9 (by decide)

private lemma at_digit (q d : ℕ) (hq : 0 < q) (hd : d < 10) :
    f (10 * q + d) = 10 * q + offset (maxDigit q) (minDigit q) d := by
  have hdig : Nat.digits 10 (10 * q + d) = d :: Nat.digits 10 q := by
    rw [Nat.add_comm (10 * q) d]
    exact Nat.digits_add 10 (by decide) d q hd (Or.inr hq.ne')
  have hmax : maxDigit (10 * q + d) = max (maxDigit q) d := by
    unfold maxDigit
    rw [hdig, List.foldl_cons, max_eq_right (Nat.zero_le d), foldl_max_seed, max_comm]
  have hmin : minDigit (10 * q + d) = min (minDigit q) d := by
    unfold minDigit
    rw [hdig, List.foldl_cons, min_eq_right (show d ≤ 9 by omega)]
    rw [foldl_min_seed (Nat.digits 10 q) (fun x hx => by
      have hx' : x < 10 := Nat.digits_lt_base (by decide) hx
      omega) d (by omega), min_comm]
  unfold f offset
  rw [hmax, hmin]
  omega

private lemma at_zero (q : ℕ) (hq : 0 < q) : f (10 * q) = 10 * q + 1 := by
  simpa [offset] using at_digit q 0 hq (by decide)

private lemma at_one (q : ℕ) (hq : 0 < q) (ha : 1 ≤ maxDigit q) (hb : 1 ≤ minDigit q) :
    f (10 * q + 1) = 10 * q + 1 + maxDigit q := by
  rw [at_digit q 1 hq (by decide)]
  simp only [offset, max_eq_left ha, min_eq_right hb, pow_one]
  omega

private lemma admissible_of_prime {q x : ℕ} (hq : 0 < q) (hp : Nat.Prime (10 * q + x)) :
    admissible x := by
  have hodd : 10 * q + x = 2 ∨ (10 * q + x) % 2 = 1 := hp.eq_two_or_odd
  refine ⟨by omega, ?_⟩
  intro h5
  have hdvd : 5 ∣ 10 * q + x := ⟨2 * q + x / 5, by omega⟩
  have heq : 10 * q + x = 5 := (hp.dvd_iff_eq (by decide : 5 ≠ 1)).1 hdvd
  omega

private lemma table : ∀ (a b : Fin 10) (d : Fin 9),
    admissible (offset a b d) → admissible (offset a b (d.val + 1)) →
    d.val = 0 ∧ 0 < b.val ∧ (a.val = 2 ∨ a.val = 6 ∨ a.val = 8) := by
  decide +kernel

private lemma nine : ∀ a b : Fin 10, offset a b 9 % 2 = 0 := by
  decide +kernel

private lemma small : ∀ n : Fin 10, ¬ (Nat.Prime (f n.val) ∧ Nat.Prime (f (n.val + 1))) := by
  have certificate : ∀ n : Fin 10,
      (f n.val % 2 = 0 ∧ f n.val ≠ 2) ∨ (f (n.val + 1) % 2 = 0 ∧ f (n.val + 1) ≠ 2) := by
    decide +kernel
  intro n hp
  rcases certificate n with ⟨he, hne⟩ | ⟨he, hne⟩
  · have h := hp.1.eq_two_or_odd
    omega
  · have h := hp.2.eq_two_or_odd
    omega

private lemma pair_digits {q d : ℕ} (hq : 0 < q) (hd : d < 10)
    (hp : Nat.Prime (f (10 * q + d))) (hp' : Nat.Prime (f (10 * q + d + 1))) :
    d = 0 ∧ 0 < minDigit q ∧ (maxDigit q = 2 ∨ maxDigit q = 6 ∨ maxDigit q = 8) := by
  have hm := maxDigit_lt q
  have hl := minDigit_lt q
  let a : Fin 10 := ⟨maxDigit q, hm⟩
  let b : Fin 10 := ⟨minDigit q, hl⟩
  have hpa : Nat.Prime (10 * q + offset (maxDigit q) (minDigit q) d) := by
    rw [← at_digit q d hq hd]
    exact hp
  have first : admissible (offset (maxDigit q) (minDigit q) d) := admissible_of_prime hq hpa
  by_cases h9 : d = 9
  · subst h9
    have even : offset (maxDigit q) (minDigit q) 9 % 2 = 0 := nine a b
    omega
  · have hd1 : d + 1 < 10 := by omega
    have hp2 : Nat.Prime (f (10 * q + (d + 1))) := by
      simpa only [Nat.add_assoc] using hp'
    have hpb : Nat.Prime (10 * q + offset (maxDigit q) (minDigit q) (d + 1)) := by
      rw [← at_digit q (d + 1) hq hd1]
      exact hp2
    exact table a b ⟨d, by omega⟩ first (admissible_of_prime hq hpb)

private theorem classify (n : ℕ) :
    (0 < n ∧ Nat.Prime (f n) ∧ Nat.Prime (f (n + 1))) ↔
      ∃ q : ℕ, n = 10 * q ∧ 0 < q ∧ 0 < minDigit q ∧
        (maxDigit q = 2 ∨ maxDigit q = 6 ∨ maxDigit q = 8) ∧
        Nat.Prime (10 * q + 1) ∧ Nat.Prime (10 * q + 1 + maxDigit q) := by
  constructor
  · rintro ⟨hpos, hp, hp'⟩
    have large : 10 ≤ n := by
      by_contra hlt
      have hn : n < 10 := by omega
      exact small ⟨n, hn⟩ ⟨hp, hp'⟩
    obtain ⟨q, d, hq, hd, hnd⟩ :
        ∃ q d : ℕ, 0 < q ∧ d < 10 ∧ n = 10 * q + d :=
      ⟨n / 10, n % 10, by omega, Nat.mod_lt _ (by decide), by omega⟩
    subst hnd
    obtain ⟨hd0, hb, ha⟩ := pair_digits hq hd hp hp'
    subst hd0
    have hp0 : Nat.Prime (10 * q + 1) := by
      rw [Nat.add_zero, at_zero q hq] at hp
      exact hp
    have hp1 : Nat.Prime (10 * q + 1 + maxDigit q) := by
      rw [at_one q hq (by omega) hb] at hp'
      exact hp'
    exact ⟨q, by omega, hq, hb, ha, hp0, hp1⟩
  · rintro ⟨q, rfl, hq, hb, ha, hp, hp'⟩
    refine ⟨by omega, ?_, ?_⟩
    · rw [at_zero q hq]
      exact hp
    · rw [at_one q hq (by omega) hb]
      exact hp'

/-- Prefixes `q` of a witness `n = 10 * q` with largest digit `d`. -/
private def prefixes (d : ℕ) : Set ℕ :=
  {q : ℕ | 0 < q ∧ 0 < minDigit q ∧ maxDigit q = d ∧
    Nat.Prime (10 * q + 1) ∧ Nat.Prime (10 * q + 1 + d)}

/-- Infinitely many witnesses whose prefix has largest digit 2 (prime gap 2). -/
def H1 : Prop := (prefixes 2).Infinite

/-- Infinitely many witnesses whose prefix has largest digit 6 (prime gap 6). -/
def H2 : Prop := (prefixes 6).Infinite

/-- Infinitely many witnesses whose prefix has largest digit 8 (prime gap 8). -/
def H3 : Prop := (prefixes 8).Infinite

/-- The classification, as an identity of sets: the witnesses are exactly the tenfold multiples of
the three prefix families. -/
private lemma witnesses_eq :
    {n : ℕ | 0 < n ∧ Nat.Prime (f n) ∧ Nat.Prime (f (n + 1))}
      = (fun q => 10 * q) '' prefixes 2 ∪
        ((fun q => 10 * q) '' prefixes 6 ∪ (fun q => 10 * q) '' prefixes 8) := by
  ext n
  constructor
  · intro hn
    obtain ⟨q, hnq, hq, hb, ha, hp, hp'⟩ := (classify n).1 hn
    subst hnq
    rcases ha with h | h | h
    · exact Or.inl ⟨q, ⟨hq, hb, h, hp, by simpa [h] using hp'⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨q, ⟨hq, hb, h, hp, by simpa [h] using hp'⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, ⟨hq, hb, h, hp, by simpa [h] using hp'⟩, rfl⟩)
  · intro hn
    rcases hn with ⟨q, hq, rfl⟩ | hn
    · obtain ⟨hq, hb, hd, hp, hp'⟩ := hq
      exact (classify (10 * q)).2
        ⟨q, rfl, hq, hb, Or.inl hd, hp, by simpa [hd] using hp'⟩
    rcases hn with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨hq, hb, hd, hp, hp'⟩ := hq
      exact (classify (10 * q)).2
        ⟨q, rfl, hq, hb, Or.inr (Or.inl hd), hp, by simpa [hd] using hp'⟩
    · obtain ⟨hq, hb, hd, hp, hp'⟩ := hq
      exact (classify (10 * q)).2
        ⟨q, rfl, hq, hb, Or.inr (Or.inr hd), hp, by simpa [hd] using hp'⟩

/-- The union of the three prefix families, scaled up by ten: an infinite union of three infinite
sets. -/
private lemma three_families (hs : ((fun q => 10 * q) '' prefixes 2).Infinite)
    (ht : ((fun q => 10 * q) '' prefixes 6).Infinite)
    (hu : ((fun q => 10 * q) '' prefixes 8).Infinite) :
    ((fun q => 10 * q) '' prefixes 2 ∪
      ((fun q => 10 * q) '' prefixes 6 ∪ (fun q => 10 * q) '' prefixes 8)).Infinite := by
  have hAB : ((fun q => 10 * q) '' prefixes 2 ∪
      (fun q => 10 * q) '' prefixes 6).Infinite := Set.infinite_union.2 (Or.inl hs)
  have hBC : ((fun q => 10 * q) '' prefixes 6 ∪
      (fun q => 10 * q) '' prefixes 8).Infinite := Set.infinite_union.2 (Or.inl ht)
  have hall : ((fun q => 10 * q) '' prefixes 2 ∪
      ((fun q => 10 * q) '' prefixes 6 ∪ (fun q => 10 * q) '' prefixes 8)).Infinite :=
    hAB.mono (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx))
  exact hall

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a097386.main := by
  intro h1 h2 h3
  have hinj : ∀ d : ℕ, Set.InjOn (fun q : ℕ => 10 * q) (prefixes d) := by
    intro d a _ b _ h
    have h' : 10 * a = 10 * b := h
    omega
  have i1 : ((fun q => 10 * q) '' prefixes 2).Infinite :=
    (Set.infinite_image_iff (hinj 2)).2 h1
  have i2 : ((fun q => 10 * q) '' prefixes 6).Infinite :=
    (Set.infinite_image_iff (hinj 6)).2 h2
  have i3 : ((fun q => 10 * q) '' prefixes 8).Infinite :=
    (Set.infinite_image_iff (hinj 8)).2 h3
  show Set.Infinite {n : ℕ | 0 < n ∧ Nat.Prime (f n) ∧ Nat.Prime (f (n + 1))}
  rw [witnesses_eq]
  exact three_families i1 i2 i3

end OMA.R_oeis_a097386_R1
