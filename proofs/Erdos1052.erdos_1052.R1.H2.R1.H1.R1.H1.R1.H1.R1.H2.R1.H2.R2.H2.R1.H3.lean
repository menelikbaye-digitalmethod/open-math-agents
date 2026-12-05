import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.  Credit: @pat198707.

A finite search.  The set `P` of simple odd primes contains `5, 7, 11, 23, 43, 137, 257, 547`, not `13`, nothing owns
`257` or `547`, and the factor `3 ^ 8` bound leaves at most `3 ^ 2` for the other `p + 1`.  With these the least-prime
window search closes.  The verified search is @aroth01's (proof of step `...H4.R1.H4.R1.H2.R1.H1.R1.H2` of the same
problem), on base lemmas of @adammcarter.  New here: the budget of threes, which bounds both the candidates and the
primes `2 ^ i * 3 ^ j - 1` still to come, and the evaluation in chunks.
-/

namespace OMA.P_Erdos1052_e7_a8

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)

-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` is a parameter.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => (!(Nat.beq c 257) && !(Nat.beq c 547)) && X.all (fun x => !(Nat.beq ((x + 1) % c) 0)))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (!(Nat.beq y 257) && !(Nat.beq y 547)) && (y :: X).all (fun x => !(Nat.beq ((x + 1) % y) 0)) then [y] else []) ++
    O.filter (fun c => !(Nat.beq ((y + 1) % c) 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (z t : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (t + 1)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- How many more factors `3` the numbers `x + 1` may contain. -/
def tOf (S : ℕ) : ℕ :=
  if S % 2187 == 0 then 0 else if S % 729 == 0 then 1 else if S % 243 == 0 then 2 else if S % 81 == 0 then 3
  else if S % 27 == 0 then 4 else if S % 9 == 0 then 5 else if S % 3 == 0 then 6 else 7

/-- The candidates of the state `X`. -/
def cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (tOf (succProd X)) (opens X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (4374 * Pi) (2188 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * (z ^ 7 + 1) * S * (N + 1) ^ (O.length + (tOf S + 1)))
      (2 * 2 ^ 64 * z ^ 7 * Pi * (N - 1) ^ (O.length + tOf S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA z (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`, `K' = 1 + z ^ e`,
`32 ≤ e`, `m = 2 mod 4`). -/
structure Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 3 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ 7 + 1) / (z : ℚ) ^ 7
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hze : z = 3
  hKe : K = 2187
  hKe2 : K' = 2188
  h5 : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  ho : ∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 257) (h6 : c ≠ 547)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  have hb : ∀ a b : ℕ, a ≠ b → Nat.beq a b = false := fun a b hab => by
    cases hh : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hh) hab
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  exact ⟨⟨hb _ _ h5, hb _ _ h6⟩, fun x hx => hb _ _ fun hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (!(Nat.beq c 257) && !(Nat.beq c 547)) &&
        (y :: X).all (fun x => !(Nat.beq ((x + 1) % c) 0))) X =
      List.filter (fun c => (!(Nat.beq ((y + 1) % c) 0)) && ((!(Nat.beq c 257) && !(Nat.beq c 547)) &&
        X.all (fun x => !(Nat.beq ((x + 1) % c) 0)))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases (Nat.beq ((y + 1) % c) 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

theorem tOf_dvd (S : ℕ) : 3 ^ (7 - tOf S) ∣ S ∧ tOf S ≤ 7 := by
  unfold tOf
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h1), by norm_num⟩
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h2), by norm_num⟩
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h3), by norm_num⟩
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h4), by norm_num⟩
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h5), by norm_num⟩
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h6), by norm_num⟩
    | exact ⟨Nat.dvd_of_mod_eq_zero (by simpa using h7), by norm_num⟩
    | exact ⟨one_dvd _, le_refl _⟩

/-- What members of `P` outside `X` contribute fits into the budget of threes. -/
theorem budget_gen {P : Finset ℕ} (h5 : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)) {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hXn : X.Nodup) {T : Finset ℕ} {k : ℕ} (hT : ∀ q ∈ T, q ∈ P ∧ q ∉ X) (hk : 3 ^ k ∣ ∏ q ∈ T, (q + 1)) :
    k ≤ tOf (succProd X) := by
  classical
  by_contra! hcon
  apply h5
  have hdisj : Disjoint X.toFinset T := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (hT q hq').2 (List.mem_toFinset.mp hq)
  have hsub : X.toFinset ∪ T ⊆ P := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact hXP q (List.mem_toFinset.mp h)
    · exact (hT q h).1
  have hdvd : succProd X * ∏ q ∈ T, (q + 1) ∣ ∏ p ∈ P, (p + 1) := by
    rw [← succProd_eq hXn, ← Finset.prod_union hdisj]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  refine dvd_trans ?_ hdvd
  obtain ⟨hS, hle⟩ := tOf_dvd (succProd X)
  exact (pow_dvd_pow 3 (by omega : 8 ≤ 7 - tOf (succProd X) + k)).trans
    (pow_add 3 (7 - tOf (succProd X)) k ▸ mul_dvd_mul hS hk)

theorem budget {P : Finset ℕ} (h5 : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)) {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hXn : X.Nodup) {T : Finset ℕ} (hT : ∀ q ∈ T, q ∈ P ∧ q ∉ X ∧ 3 ∣ q + 1) :
    T.card ≤ tOf (succProd X) := by
  refine budget_gen h5 hXP hXn (T := T) (fun q hq => ⟨(hT q hq).1, (hT q hq).2.1⟩) ?_
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (hT q hq).2.2

theorem budget_one {P : Finset ℕ} (h5 : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)) {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hXn : X.Nodup) {p j : ℕ} (hp : p ∈ P) (hpX : p ∉ X) (hj : 3 ^ j ∣ p + 1) : j ≤ tOf (succProd X) :=
  budget_gen h5 hXP hXn (T := {p})
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact ⟨hp, hpX⟩) (by simpa using hj)

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands z X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C.hz5
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => (C.ho p hp).1 (e ▸ hcp)) (fun e => (C.ho p hp).2 (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < tOf (succProd X) + 1 := Nat.lt_succ_of_le (budget_one C.h5 hXP hXn hp hpX (C.hze ▸ hjdvd))
  have hmem : d ∈ subProdsLe (N / z ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  rw [C.hKe, C.hKe2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
            (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {z S Pi N E : ℕ} (hz : 3 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (z ^ 7 + 1) * S * (N + 1) ^ (E + 1) <
      2 * 2 ^ 64 * z ^ 7 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 7 + 1) / (z : ℚ) ^ 7) * ((S : ℚ) / Pi) *
      ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 7 + 1) / (z : ℚ) ^ 7) * ((S : ℚ) / Pi) *
      ((((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E) *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ 7 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * (z : ℚ) ^ 7 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow, pow_succ]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem five_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : (succProd X % 6561 == 0) = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  apply C.h5
  rw [beq_iff_eq] at hchk
  refine (Nat.dvd_of_mod_eq_zero hchk).trans ?_
  rw [← succProd_eq hXn]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx => hXP x (List.mem_toFinset.mp hx)

theorem low_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 3 ≤ z := by
    have := C.hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C.hz5
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => (C.ho q hqP).1 (e ▸ (hg q).1)) (fun e => (C.ho q hqP).2 (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ tOf (succProd X) := by
    have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1)).card ≤ tOf (succProd X) :=
      budget C.h5 hXP hXn fun q hq => by
        obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
        have hqR := (Finset.mem_filter.mp hq1).1
        exact ⟨hRP q hqR, hQX q (hRQ q hqR), C.hze ▸ hzq⟩
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardB)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + tOf (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, pow_add, mul_assoc]
    have hBC := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (pow_nonneg hB0 _)
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq (E := (opens X).length + tOf (succProd X)) hz4 hN5 hPipos (by
    rw [← add_assoc] at hnum
    exact hnum)
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 7 + 1) / (z : ℚ) ^ 7) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + tOf (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 7 + 1) / (z : ℚ) ^ 7) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hQle hSq
    refine (mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, mul_assoc]
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y`
the closure moves to `y`, without `y` the search goes on in the same window. -/
def search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    (S % 6561 == 0 || upOkA Pi S) || lowOkA z O S Pi N || holes.any (fun h => Nat.beq h.2.2 N && (h.1 == X && h.2.1 == Y)) ||
      match firstLive X Y (l.length + 1) l with
      | none => search z holes f X Y (2 * N - 1) O S Pi (candsA z (tOf S) O (2 * N - 1))
      | some (y, r) =>
        search z holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA z (tOf ((y + 1) * S)) (opensCons y X O) y) &&
          search z holes f X (y :: Y) N O S Pi r

theorem sound {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search z holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact five_kill C hs h
      · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, Nat.beq_eq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA z (tOf ((y + 1) * succProd X)) (opensCons y X (opens X)) y = cands z (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
def searchAt (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  search 3 holes 20000 X Y N (opens X) (succProd X) X.prod (cands 3 X N)

theorem chunk_sound {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : searchAt holes X Y N = true) : St P X Y N → False :=
  sound C holes hh 20000 X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

/-- A chunk search with no holes: the emptiness of the hole list discharges `chunk_sound`. -/
private theorem csNil {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') {X Y : List ℕ} {N : ℕ}
    (h : searchAt [] X Y N = true) (hN : 1 ≤ N) : St P X Y N → False :=
  chunk_sound C [] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N ⟨⟩
  ) _ _ _ hN h

-- Section 7. The evaluations.

set_option maxHeartbeats 0 in
theorem c0 : searchAt [] [499711, 2143, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [228223, 158581, 131941, 131071, 72223, 37591, 31231, 15493, 9397, 8191, 4513, 1951, 487, 73, 3, 13] 499711 = true := by decide +kernel

def d0 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c0 (by norm_num)

set_option maxHeartbeats 0 in
theorem c1 : searchAt [] [8191, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [4957, 4513, 2143, 1951, 487, 73, 3, 13] 8191 = true := by decide +kernel

def d1 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c1 (by norm_num)

set_option maxHeartbeats 0 in
theorem c2 : searchAt [] [2143, 1951, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1783, 487, 73, 3, 13] 2143 = true := by decide +kernel

def d2 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c2 (by norm_num)

set_option maxHeartbeats 0 in
theorem c3 : searchAt [([499711, 2143, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [228223, 158581, 131941, 131071, 72223, 37591, 31231, 15493, 9397, 8191, 4513, 1951, 487, 73, 3, 13], 499711), ([8191, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [4957, 4513, 2143, 1951, 487, 73, 3, 13], 8191)] [1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 73, 3, 13] 1783 = true := by decide +kernel

theorem d3 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 73, 3, 13] 1783 → False :=
  chunk_sound C [([499711, 2143, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [228223, 158581, 131941, 131071, 72223, 37591, 31231, 15493, 9397, 8191, 4513, 1951, 487, 73, 3, 13], 499711), ([8191, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [4957, 4513, 2143, 1951, 487, 73, 3, 13], 8191)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d0 C
    · exact d1 C) _ _ _ (by norm_num) c3

set_option maxHeartbeats 0 in
theorem c4 : searchAt [] [1994623, 1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1925827, 1114111, 1048573, 556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13] 1994623 = true := by decide +kernel

def d4 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c4 (by norm_num)

set_option maxHeartbeats 0 in
theorem c5 : searchAt [([1994623, 1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1925827, 1114111, 1048573, 556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13], 1994623)] [1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13] 1048447 = true := by decide +kernel

theorem d5 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13] 1048447 → False :=
  chunk_sound C [([1994623, 1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1925827, 1114111, 1048573, 556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13], 1994623)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d4 C) _ _ _ (by norm_num) c5

set_option maxHeartbeats 0 in
theorem c6 : searchAt [([1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13], 1048447)] [524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13] 524287 = true := by decide +kernel

theorem d6 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13] 524287 → False :=
  chunk_sound C [([1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [556987, 552703, 262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13], 1048447)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d5 C) _ _ _ (by norm_num) c6

set_option maxHeartbeats 0 in
theorem c7 : searchAt [] [284407, 16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [217201, 149503, 131071, 79423, 74167, 34543, 18541, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 284407 = true := by decide +kernel

def d7 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c7 (by norm_num)

set_option maxHeartbeats 0 in
theorem c8 : searchAt [] [16777183, 524287, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [9492991, 6950431, 4194271, 2373247, 1114111, 1048573, 1048447, 556987, 262111, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 16777183 = true := by decide +kernel

def d8 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c8 (by norm_num)

set_option maxHeartbeats 0 in
theorem c9 : searchAt [] [1048447, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [556987, 524287, 262111, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 1048447 = true := by decide +kernel

def d9 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c9 (by norm_num)

set_option maxHeartbeats 0 in
theorem c10 : searchAt [] [2373247, 524287, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1114111, 1048573, 524221, 217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 2373247 = true := by decide +kernel

def d10 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c10 (by norm_num)

set_option maxHeartbeats 0 in
theorem c11 : searchAt [] [524221, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 524221 = true := by decide +kernel

def d11 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c11 (by norm_num)

set_option maxHeartbeats 0 in
theorem c12 : searchAt [] [1048447, 524287, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [556987, 262111, 217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 1048447 = true := by decide +kernel

def d12 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c12 (by norm_num)

set_option maxHeartbeats 0 in
theorem c13 : searchAt [([16777183, 524287, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [9492991, 6950431, 4194271, 2373247, 1114111, 1048573, 1048447, 556987, 262111, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 16777183), ([1048447, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [556987, 524287, 262111, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 1048447)] [217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 217201 = true := by decide +kernel

theorem d13 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 217201 → False :=
  chunk_sound C [([16777183, 524287, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [9492991, 6950431, 4194271, 2373247, 1114111, 1048573, 1048447, 556987, 262111, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 16777183), ([1048447, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [556987, 524287, 262111, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 1048447)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d8 C
    · exact d9 C) _ _ _ (by norm_num) c13

set_option maxHeartbeats 0 in
theorem c14 : searchAt [([2373247, 524287, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1114111, 1048573, 524221, 217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 2373247), ([524221, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 524221)] [262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 262111 = true := by decide +kernel

theorem d14 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 262111 → False :=
  chunk_sound C [([2373247, 524287, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1114111, 1048573, 524221, 217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 2373247), ([524221, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 524221)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d10 C
    · exact d11 C) _ _ _ (by norm_num) c14

set_option maxHeartbeats 0 in
theorem c15 : searchAt [] [217201, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [131071, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 217201 = true := by decide +kernel

def d15 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c15 (by norm_num)

set_option maxHeartbeats 0 in
theorem c16 : searchAt [([1048447, 524287, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [556987, 262111, 217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 1048447), ([217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 217201), ([262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 262111), ([217201, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [131071, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 217201)] [18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 18541 = true := by decide +kernel

theorem d16 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13] 18541 → False :=
  chunk_sound C [([1048447, 524287, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [556987, 262111, 217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 1048447), ([217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 217201), ([262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [217201, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 262111), ([217201, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [131071, 16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 217201)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d12 C
    · exact d13 C
    · exact d14 C
    · exact d15 C) _ _ _ (by norm_num) c16

set_option maxHeartbeats 0 in
theorem c17 : searchAt [([284407, 16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [217201, 149503, 131071, 79423, 74167, 34543, 18541, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 284407)] [16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [15583, 9343, 1783, 1087, 271, 67, 3, 13] 16381 = true := by decide +kernel

theorem d17 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [15583, 9343, 1783, 1087, 271, 67, 3, 13] 16381 → False :=
  chunk_sound C [([284407, 16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [217201, 149503, 131071, 79423, 74167, 34543, 18541, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 284407)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d7 C) _ _ _ (by norm_num) c17

set_option maxHeartbeats 0 in
theorem c18 : searchAt [([524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13], 524287)] [15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [9343, 1783, 1087, 271, 67, 3, 13] 15583 = true := by decide +kernel

theorem d18 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [9343, 1783, 1087, 271, 67, 3, 13] 15583 → False :=
  chunk_sound C [([524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [262111, 149503, 131071, 79423, 74167, 34543, 18541, 16381, 9343, 1783, 1087, 271, 67, 3, 13], 524287)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d6 C) _ _ _ (by norm_num) c18

set_option maxHeartbeats 0 in
theorem c19 : searchAt [([18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 18541), ([16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [15583, 9343, 1783, 1087, 271, 67, 3, 13], 16381), ([15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [9343, 1783, 1087, 271, 67, 3, 13], 15583)] [8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1783, 1087, 271, 67, 3, 13] 8191 = true := by decide +kernel

theorem d19 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1783, 1087, 271, 67, 3, 13] 8191 → False :=
  chunk_sound C [([18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 15583, 9343, 1783, 1087, 271, 67, 3, 13], 18541), ([16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [15583, 9343, 1783, 1087, 271, 67, 3, 13], 16381), ([15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [9343, 1783, 1087, 271, 67, 3, 13], 15583)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d16 C
    · exact d17 C
    · exact d18 C) _ _ _ (by norm_num) c19

set_option maxHeartbeats 0 in
theorem c20 : searchAt [] [524221, 262111, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [249727, 16381, 15607, 487, 271, 67, 3, 13] 524221 = true := by decide +kernel

def d20 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c20 (by norm_num)

set_option maxHeartbeats 0 in
theorem c21 : searchAt [] [249727, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 15607, 487, 271, 67, 3, 13] 249727 = true := by decide +kernel

def d21 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c21 (by norm_num)

set_option maxHeartbeats 0 in
theorem c22 : searchAt [] [249727, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [228223, 16381, 15607, 487, 271, 67, 3, 13] 249727 = true := by decide +kernel

def d22 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c22 (by norm_num)

set_option maxHeartbeats 0 in
theorem c23 : searchAt [] [228223, 18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [131071, 16381, 9343, 487, 271, 67, 3, 13] 228223 = true := by decide +kernel

def d23 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c23 (by norm_num)

set_option maxHeartbeats 0 in
theorem c24 : searchAt [([228223, 18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [131071, 16381, 9343, 487, 271, 67, 3, 13], 228223)] [18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 9343, 487, 271, 67, 3, 13] 18541 = true := by decide +kernel

theorem d24 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [16381, 9343, 487, 271, 67, 3, 13] 18541 → False :=
  chunk_sound C [([228223, 18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [131071, 16381, 9343, 487, 271, 67, 3, 13], 228223)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d23 C) _ _ _ (by norm_num) c24

set_option maxHeartbeats 0 in
theorem c25 : searchAt [([524221, 262111, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [249727, 16381, 15607, 487, 271, 67, 3, 13], 524221), ([249727, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 15607, 487, 271, 67, 3, 13], 249727), ([249727, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [228223, 16381, 15607, 487, 271, 67, 3, 13], 249727)] [9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 271, 67, 3, 13] 9343 = true := by decide +kernel

theorem d25 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 271, 67, 3, 13] 9343 → False :=
  chunk_sound C [([524221, 262111, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [249727, 16381, 15607, 487, 271, 67, 3, 13], 524221), ([249727, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 15607, 487, 271, 67, 3, 13], 249727), ([249727, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [228223, 16381, 15607, 487, 271, 67, 3, 13], 249727)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d20 C
    · exact d21 C
    · exact d22 C) _ _ _ (by norm_num) c25

set_option maxHeartbeats 0 in
theorem c26 : searchAt [] [16381, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [15607, 9343, 487, 271, 67, 3, 13] 16381 = true := by decide +kernel

def d26 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c26 (by norm_num)

set_option maxHeartbeats 0 in
theorem c27 : searchAt [([18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 9343, 487, 271, 67, 3, 13], 18541), ([9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 271, 67, 3, 13], 9343), ([16381, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [15607, 9343, 487, 271, 67, 3, 13], 16381)] [1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 271, 67, 3, 13] 1087 = true := by decide +kernel

theorem d27 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 271, 67, 3, 13] 1087 → False :=
  chunk_sound C [([18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [16381, 9343, 487, 271, 67, 3, 13], 18541), ([9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 271, 67, 3, 13], 9343), ([16381, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [15607, 9343, 487, 271, 67, 3, 13], 16381)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d24 C
    · exact d25 C
    · exact d26 C) _ _ _ (by norm_num) c27

set_option maxHeartbeats 0 in
theorem c28 : searchAt [] [130687, 15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [69247, 16381, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13] 130687 = true := by decide +kernel

def d28 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c28 (by norm_num)

set_option maxHeartbeats 0 in
theorem c29 : searchAt [] [138493, 69247, 16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [131071, 130687, 124561, 31231, 15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13] 138493 = true := by decide +kernel

def d29 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c29 (by norm_num)

set_option maxHeartbeats 0 in
theorem c30 : searchAt [([138493, 69247, 16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [131071, 130687, 124561, 31231, 15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 138493)] [16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13] 16381 = true := by decide +kernel

theorem d30 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13] 16381 → False :=
  chunk_sound C [([138493, 69247, 16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [131071, 130687, 124561, 31231, 15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 138493)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d29 C) _ _ _ (by norm_num) c30

set_option maxHeartbeats 0 in
theorem c31 : searchAt [([130687, 15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [69247, 16381, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 130687)] [15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [8167, 4327, 1951, 853, 487, 223, 67, 3, 13] 15493 = true := by decide +kernel

theorem d31 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [8167, 4327, 1951, 853, 487, 223, 67, 3, 13] 15493 → False :=
  chunk_sound C [([130687, 15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [69247, 16381, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 130687)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d28 C) _ _ _ (by norm_num) c31

set_option maxHeartbeats 0 in
theorem c32 : searchAt [] [8167, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [4327, 1951, 853, 487, 223, 67, 3, 13] 8167 = true := by decide +kernel

def d32 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c32 (by norm_num)

set_option maxHeartbeats 0 in
theorem c33 : searchAt [] [524287, 262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [524221, 249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13] 524287 = true := by decide +kernel

def d33 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c33 (by norm_num)

set_option maxHeartbeats 0 in
theorem c34 : searchAt [([524287, 262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [524221, 249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13], 524287)] [262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13] 262111 = true := by decide +kernel

theorem d34 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13] 262111 → False :=
  chunk_sound C [([524287, 262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [524221, 249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13], 524287)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d33 C) _ _ _ (by norm_num) c34

set_option maxHeartbeats 0 in
theorem c35 : searchAt [] [249727, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13] 249727 = true := by decide +kernel

def d35 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c35 (by norm_num)

set_option maxHeartbeats 0 in
theorem c36 : searchAt [([262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13], 262111), ([249727, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13], 249727)] [8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 8191 = true := by decide +kernel

theorem d36 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 8191 → False :=
  chunk_sound C [([262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [249727, 149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13], 262111), ([249727, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [149503, 131071, 74167, 18541, 16381, 15607, 9343, 1777, 1021, 853, 487, 223, 67, 3, 13], 249727)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d34 C
    · exact d35 C) _ _ _ (by norm_num) c36

set_option maxHeartbeats 0 in
theorem c37 : searchAt [] [9343, 8191, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [4327, 1777, 1021, 853, 487, 223, 67, 3, 13] 9343 = true := by decide +kernel

def d37 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c37 (by norm_num)

set_option maxHeartbeats 0 in
theorem c38 : searchAt [([8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 8191)] [4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 4327 = true := by decide +kernel

theorem d38 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 4327 → False :=
  chunk_sound C [([8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 8191)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d36 C) _ _ _ (by norm_num) c38

set_option maxHeartbeats 0 in
theorem c39 : searchAt [([9343, 8191, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [4327, 1777, 1021, 853, 487, 223, 67, 3, 13], 9343), ([4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 4327)] [3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 3583 = true := by decide +kernel

theorem d39 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 3583 → False :=
  chunk_sound C [([9343, 8191, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [4327, 1777, 1021, 853, 487, 223, 67, 3, 13], 9343), ([4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 4327)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d37 C
    · exact d38 C) _ _ _ (by norm_num) c39

set_option maxHeartbeats 0 in
theorem c40 : searchAt [([16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 16381), ([15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 15493), ([8167, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [4327, 1951, 853, 487, 223, 67, 3, 13], 8167)] [1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [853, 487, 223, 67, 3, 13] 1021 = true := by decide +kernel

theorem d40 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [853, 487, 223, 67, 3, 13] 1021 → False :=
  chunk_sound C [([16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [15493, 8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 16381), ([15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [8167, 4327, 1951, 853, 487, 223, 67, 3, 13], 15493), ([8167, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [4327, 1951, 853, 487, 223, 67, 3, 13], 8167)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d30 C
    · exact d31 C
    · exact d32 C) _ _ _ (by norm_num) c40

set_option maxHeartbeats 0 in
theorem c41 : searchAt [] [1777, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1021, 853, 487, 223, 67, 3, 13] 1777 = true := by decide +kernel

def d41 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c41 (by norm_num)

set_option maxHeartbeats 0 in
theorem c42 : searchAt [([3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 3583)] [1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 1951 = true := by decide +kernel

theorem d42 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [1777, 1021, 853, 487, 223, 67, 3, 13] 1951 → False :=
  chunk_sound C [([3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 3583)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d39 C) _ _ _ (by norm_num) c42

set_option maxHeartbeats 0 in
theorem c43 : searchAt [([1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [853, 487, 223, 67, 3, 13], 1021), ([1777, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1021, 853, 487, 223, 67, 3, 13], 1777), ([1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 1951)] [541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 223, 67, 3, 13] 541 = true := by decide +kernel

theorem d43 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [487, 223, 67, 3, 13] 541 → False :=
  chunk_sound C [([1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [853, 487, 223, 67, 3, 13], 1021), ([1777, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1021, 853, 487, 223, 67, 3, 13], 1777), ([1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1777, 1021, 853, 487, 223, 67, 3, 13], 1951)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d40 C
    · exact d41 C
    · exact d42 C) _ _ _ (by norm_num) c43

set_option maxHeartbeats 0 in
theorem c44 : searchAt [([541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 223, 67, 3, 13], 541)] [271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [223, 67, 3, 13] 271 = true := by decide +kernel

theorem d44 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [223, 67, 3, 13] 271 → False :=
  chunk_sound C [([541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 223, 67, 3, 13], 541)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d43 C) _ _ _ (by norm_num) c44

set_option maxHeartbeats 0 in
theorem c45 : searchAt [([2143, 1951, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1783, 487, 73, 3, 13], 2143), ([1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 73, 3, 13], 1783)] [67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [3, 13] 67 = true := by decide +kernel

theorem d45 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [3, 13] 67 → False :=
  chunk_sound C [([2143, 1951, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1783, 487, 73, 3, 13], 2143), ([1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 73, 3, 13], 1783)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d2 C
    · exact d3 C) _ _ _ (by norm_num) c45

set_option maxHeartbeats 0 in
theorem c46 : searchAt [([8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1783, 1087, 271, 67, 3, 13], 8191), ([1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 271, 67, 3, 13], 1087), ([271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [223, 67, 3, 13], 271), ([67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [3, 13], 67)] [61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [3, 13] 61 = true := by decide +kernel

theorem d46 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547] [3, 13] 61 → False :=
  chunk_sound C [([8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [1783, 1087, 271, 67, 3, 13], 8191), ([1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [487, 271, 67, 3, 13], 1087), ([271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [223, 67, 3, 13], 271), ([67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [3, 13], 67)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d19 C
    · exact d27 C
    · exact d44 C
    · exact d45 C) _ _ _ (by norm_num) c46

set_option maxHeartbeats 0 in
theorem c47 : searchAt [] [47, 37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547] [41, 17, 3, 13] 47 = true := by decide +kernel

def d47 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') := csNil C c47 (by norm_num)

set_option maxHeartbeats 0 in
theorem c48 : searchAt [([47, 37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547], [41, 17, 3, 13], 47)] [37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547] [17, 3, 13] 37 = true := by decide +kernel

theorem d48 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547] [17, 3, 13] 37 → False :=
  chunk_sound C [([47, 37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547], [41, 17, 3, 13], 47)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d47 C) _ _ _ (by norm_num) c48

set_option maxHeartbeats 0 in
theorem c49 : searchAt [([61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [3, 13], 61)] [17, 5, 7, 11, 23, 43, 137, 257, 547] [3, 13] 17 = true := by decide +kernel

theorem d49 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [17, 5, 7, 11, 23, 43, 137, 257, 547] [3, 13] 17 → False :=
  chunk_sound C [([61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547], [3, 13], 61)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d46 C) _ _ _ (by norm_num) c49

set_option maxHeartbeats 0 in
theorem c50 : searchAt [([37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547], [17, 3, 13], 37)] [19, 5, 7, 11, 23, 43, 137, 257, 547] [17, 3, 13] 19 = true := by decide +kernel

theorem d50 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [19, 5, 7, 11, 23, 43, 137, 257, 547] [17, 3, 13] 19 → False :=
  chunk_sound C [([37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547], [17, 3, 13], 37)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩)
    · exact d48 C) _ _ _ (by norm_num) c50

set_option maxHeartbeats 0 in
theorem c51 : searchAt [([17, 5, 7, 11, 23, 43, 137, 257, 547], [3, 13], 17), ([19, 5, 7, 11, 23, 43, 137, 257, 547], [17, 3, 13], 19)] [5, 7, 11, 23, 43, 137, 257, 547] [13] 3 = true := by decide +kernel

theorem d51 {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 3 P m K K') : St P [5, 7, 11, 23, 43, 137, 257, 547] [13] 3 → False :=
  chunk_sound C [([17, 5, 7, 11, 23, 43, 137, 257, 547], [3, 13], 17), ([19, 5, 7, 11, 23, 43, 137, 257, 547], [17, 3, 13], 19)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq]
    rintro X Y N (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact d49 C
    · exact d50 C) _ _ _ (by norm_num) c51


-- Section 8. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro a P ha _ _ _ hP hsub ho h3 E h13
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts (K := 2187) (K' := 2188) (N := {3}) (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    (fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 7 by norm_num at hd ⊢; exact hd)))) E
  refine d51 (m := a) (K := 2187) (K' := 2188)
    { hz := Nat.prime_three
      hz5 := le_refl 3
      hP := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
      E := E
      hK0 := by norm_num
      hKK := by norm_num
      hKq := by norm_num
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp
      hze := rfl
      hKe := rfl
      hKe2 := rfl
      h5 := h3
      ho := ho
      hm := by omega } ⟨fun x hx => hsub ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simpa using hx
  · rw [List.mem_singleton.mp hy]
    exact h13
  · have := (hP p hp).1.two_le
    have := (hP p hp).2.1
    omega

end OMA.P_Erdos1052_e7_a8

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H3 :=
  OMA.P_Erdos1052_e7_a8.step_proof
