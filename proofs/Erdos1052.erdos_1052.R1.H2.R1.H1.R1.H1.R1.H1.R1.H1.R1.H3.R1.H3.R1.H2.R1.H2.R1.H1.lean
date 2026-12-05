import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1

Case H1 of reduction `...R1.H3.R1.H3_R1.H2.R1.H2.R1` (367 ∣ n, not 5503 ∣ n, 131071 ∣ n, 524287 ∣ n): unitary perfect numbers `n = 2 ^ a * 3 ^ 5 * (simple odd
primes)` with `2 ^ 44 ∣ a` have `a ≤ 63`.

Method and Sections 1-6: the kernel-checked frontier search of the odd-`a` proofs of the sibling steps
`...R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1` to `.H4` (lefttosolve2/open-math-agents PR 42246 and PR 42264), copied with
these changes for even `a`:
* Ledger. `3` does not divide `2 ^ a + 1`, so the `p + 1` of the simple primes carry exactly `3 ^ 5`:
  `Ctx.led` says `¬ 3 ^ 6 ∣ ∏ (p + 1)` and `ledgerLeftA` counts up to `5`.
* Reserved prime. `2 ^ a + 1 ≡ 2 (mod 3)` has a prime factor `q ≡ 2 (mod 3)`; it is a simple prime with `3 ∣ q + 1`,
  and `q ∣ 2 ^ a + 1` with `2 ^ 44 ∣ a` gives `2 ^ 45 ∣ q - 1`, so `q > Bnd = 2 ^ 45` (`Ctx.res`). While the
  window and `X` lie at or below `Bnd` (`smallB`), the candidates still use the ledger `3 ^ 5` (`lev`), since `q`
  takes one factor `3` outside them.
The search from `X = [524287, 131071, 367, 23, 31, 61]`, `Y = [5503, 3]`, `N = 3` has 78484 nodes, cut by a script into 84 pieces (Section 7).
-/

namespace OMA.P_Erdos1052_z3_e5_even_v44_R1_H2_R1_H2_R1_case1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The reserved prime is above `Bnd`. -/
def Bnd : ℕ := 2 ^ 45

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
  [3].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The ledger exponent of a window: `5` while the reserved prime (above `Bnd`) can be neither in `X` nor in the
window, `6` otherwise. -/
def lev (small : Bool) : ℕ := if small then 5 else 6

/-- The window `[N, 2 * N - 1)` and every member of `X` lie at or below `Bnd`. -/
def smallB (X : List ℕ) (N : ℕ) : Bool := Nat.ble (2 * N) Bnd && X.all (fun x => Nat.ble x Bnd)

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) (small : Bool) : List ℕ :=
  (((List.range (lev small)).filter (fun j => (3 ^ j * S) % 3 ^ (lev small) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N) &&
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 233, 229, 211, 181, 251, 241, 239, 257, 227, 223, 199, 197, 191, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 193].all (fun q => v % q != 0 || v == q))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N (smallB X N)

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
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  res : ∃ q ∈ P, Bnd < q ∧ 3 ∣ q + 1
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
  have hsm : ∀ q ∈ [3], 1 < q := by decide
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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < lev (smallB X N) ∧ ¬ 3 ^ lev (smallB X N) ∣ 3 ^ j * succProd X := by
    cases hsm : smallB X N
    · refine ⟨?_, fun h2 => ?_⟩
      · by_contra hj
        exact C.led (((pow_dvd_pow 3 (by simp [lev] at hj; omega : 6 ≤ j)).trans hjdvd).trans
          (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
      · have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
        have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
          (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
        rw [Finset.prod_singleton] at h4
        exact C.led (h2.trans (h3.trans h4))
    · obtain ⟨q, hqP, hqB, hq3⟩ := C.res
      simp only [smallB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hsm
      have hpq : p ≠ q := by omega
      have hqX : q ∉ X := fun hq => by
        have := hsm.2 q hq
        omega
      have h4 := prod_mul_dvd hXP hXn (T := {p, q})
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hp
          · rw [Finset.mem_singleton.mp hx]; exact hqP)
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hpX
          · rw [Finset.mem_singleton.mp hx]; exact hqX)
      rw [Finset.prod_pair hpq] at h4
      refine ⟨?_, fun h2 => ?_⟩
      · by_contra hj
        simp [lev] at hj
        have h5 : 3 ^ 6 ∣ (p + 1) * (q + 1) := by
          have : 3 ^ 6 = 3 ^ 5 * 3 := by norm_num
          rw [this]
          exact Nat.mul_dvd_mul ((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd) hq3
        exact C.led (h5.trans ((Dvd.intro _ rfl).trans h4))
      · simp [lev] at h2
        have h5 : 3 ^ 6 ∣ (p + 1) * (q + 1) * succProd X := by
          have e : 3 ^ 6 = 3 ^ 5 * 3 := by norm_num
          have e2 : (p + 1) * (q + 1) * succProd X = ((p + 1) * succProd X) * (q + 1) := by ring
          rw [e, e2]
          exact Nat.mul_dvd_mul (h2.trans (Nat.mul_dvd_mul_right hjdvd _)) hq3
        exact C.led (h5.trans h4)
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL.1, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN', ?_⟩
    · rw [bne_iff_ne]
      exact fun h0 => hjL.2 (Nat.dvd_of_mod_eq_zero h0)
    · have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 233, 229, 211, 181, 251, 241, 239, 257, 227, 223, 199, 197, 191, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 193], 1 < q := by decide
      rw [List.all_eq_true]
      intro q hq
      have hq1 : 1 < q := hsm q hq
      rw [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      by_cases hpq : p = q
      · exact Or.inr hpq
      · left
        intro hm
        rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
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

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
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
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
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
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1) (smallB X (2 * N - 1)))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y (smallB (y :: X) y)) &&
          search holes f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rw [Bool.and_eq_true, Nat.blt_eq] at this
          exact this.1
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
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y (smallB (y :: X) y) =
              cands (y :: X) y := by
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
  search holes 100000 X Y N (opens X) (succProd X) X.prod (cands X N)

/-- A chunk with no holes needs no closure assumptions. -/
theorem no_holes {P : Finset ℕ} :
    ∀ X Y N, (X, Y, N) ∈ ([] : List (List ℕ × List ℕ × ℕ)) → St P X Y N → False :=
  fun _ _ _ hmem => absurd hmem List.not_mem_nil

/-- Soundness of one evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).

def x73200 : List ℕ := [47, 43, 19, 13, 11, 7, 5, 524287, 131071, 367, 23, 31, 61]
def y73200 : List ℕ := [37, 5503, 3]

set_option maxHeartbeats 0 in
theorem c73200 : searchAt [] x73200 y73200 47 = true := by
  decide +kernel

theorem d73200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73200 y73200 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c73200

def x69872 : List ℕ := [26161, 8191, 523, 131, 127, 103, 73, 37] ++ x73200.drop 2
def y69872 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c69872 : searchAt [] x69872 y69872 26161 = true := by
  decide +kernel

theorem d69872 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69872 y69872 26161 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c69872

def x67960 : List ℕ := [210943, 18541] ++ x69872.tail
def y67960 : List ℕ := 66943 :: y69872.tail

set_option maxHeartbeats 0 in
theorem c67960 : searchAt [] x67960 y67960 210943 = true := by
  decide +kernel

theorem d67960 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67960 y67960 210943 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c67960

def x67954 : List ℕ := x67960.tail
def y67954 : List ℕ := y69872.tail

set_option maxHeartbeats 0 in
theorem c67954 : searchAt [(x67960, y67960, 210943)] x67954 y67954 18541 = true := by
  decide +kernel

theorem d67954 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67954 y67954 18541 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d67960 C
    ) _ _ _ _ (by norm_num) c67954

def x67931 : List ℕ := x69872.drop 5
def y67931 : List ℕ := y69872.drop 7

set_option maxHeartbeats 0 in
theorem c67931 : searchAt [(x69872, y69872, 26161), (x67954, y67954, 18541)] x67931 y67931 103 = true := by
  decide +kernel

theorem d67931 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67931 y67931 103 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d69872 C
    · exact d67954 C
    ) _ _ _ _ (by norm_num) c67931

def x64235 : List ℕ := [210943, 8191, 6007, 1627, 751, 127, 103, 47] ++ x69872.drop 7
def y64235 : List ℕ := [26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c64235 : searchAt [] x64235 y64235 210943 = true := by
  decide +kernel

theorem d64235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64235 y64235 210943 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c64235

def x64221 : List ℕ := x64235.drop 2
def y64221 : List ℕ := y64235.drop 4

set_option maxHeartbeats 0 in
theorem c64221 : searchAt [(x64235, y64235, 210943)] x64221 y64221 6007 = true := by
  decide +kernel

theorem d64221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64221 y64221 6007 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d64235 C
    ) _ _ _ _ (by norm_num) c64221

def x64213 : List ℕ := x64235.drop 4
def y64213 : List ℕ := y64235.drop 6

set_option maxHeartbeats 0 in
theorem c64213 : searchAt [(x64221, y64221, 6007)] x64213 y64213 751 = true := by
  decide +kernel

theorem d64213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64213 y64213 751 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d64221 C
    ) _ _ _ _ (by norm_num) c64213

def x63355 : List ℕ := 73 :: x64235.drop 7
def y63355 : List ℕ := [43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c63355 : searchAt [] x63355 y63355 73 = true := by
  decide +kernel

theorem d63355 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63355 y63355 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c63355

def x63354 : List ℕ := x63355.tail
def y63354 : List ℕ := y63355

set_option maxHeartbeats 0 in
theorem c63354 : searchAt [(x64213, y64213, 751), (x63355, y63355, 73)] x63354 y63354 47 = true := by
  decide +kernel

theorem d63354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63354 y63354 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d64213 C
    · exact d63355 C
    ) _ _ _ _ (by norm_num) c63354

def x57911 : List ℕ := [909247, 52321, 26161, 16381, 14207, 8191, 127, 103, 43] ++ x63354.tail
def y57911 : List ℕ := [504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c57911 : searchAt [] x57911 y57911 909247 = true := by
  decide +kernel

theorem d57911 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57911 y57911 909247 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c57911

def x57899 : List ℕ := x57911.drop 3
def y57899 : List ℕ := y57911.drop 2

set_option maxHeartbeats 0 in
theorem c57899 : searchAt [(x57911, y57911, 909247)] x57899 y57899 16381 = true := by
  decide +kernel

theorem d57899 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57899 y57899 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d57911 C
    ) _ _ _ _ (by norm_num) c57899

def x53799 : List ℕ := [563663, 75181, 37591, 16381, 11743] ++ x57911.drop 5
def y53799 : List ℕ := [528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183] ++ y57911.drop 4

set_option maxHeartbeats 0 in
theorem c53799 : searchAt [] x53799 y53799 563663 = true := by
  decide +kernel

theorem d53799 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53799 y53799 563663 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c53799

def x53268 : List ℕ := 528383 :: x53799.tail
def y53268 : List ℕ := y53799.tail

set_option maxHeartbeats 0 in
theorem c53268 : searchAt [] x53268 y53268 528383 = true := by
  decide +kernel

theorem d53268 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53268 y53268 528383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c53268

def x52530 : List ℕ := 393143 :: x53799.tail
def y52530 : List ℕ := y53268.tail

set_option maxHeartbeats 0 in
theorem c52530 : searchAt [] x52530 y52530 393143 = true := by
  decide +kernel

theorem d52530 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52530 y52530 393143 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c52530

def x52143 : List ℕ := 70457 :: x53799.drop 2
def y52143 : List ℕ := y53799.drop 5

set_option maxHeartbeats 0 in
theorem c52143 : searchAt [] x52143 y52143 70457 = true := by
  decide +kernel

theorem d52143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52143 y52143 70457 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c52143

def x52046 : List ℕ := x52143.tail
def y52046 : List ℕ := y53799.drop 8

set_option maxHeartbeats 0 in
theorem c52046 : searchAt [(x53799, y53799, 563663), (x53268, y53268, 528383), (x52530, y52530, 393143), (x52143, y52143, 70457)] x52046 y52046 37591 = true := by
  decide +kernel

theorem d52046 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52046 y52046 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d53799 C
    · exact d53268 C
    · exact d52530 C
    · exact d52143 C
    ) _ _ _ _ (by norm_num) c52046

def x51500 : List ℕ := 14207 :: x53799.drop 4
def y51500 : List ℕ := y52143.drop 7

set_option maxHeartbeats 0 in
theorem c51500 : searchAt [] x51500 y51500 14207 = true := by
  decide +kernel

theorem d51500 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51500 y51500 14207 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c51500

def x48181 : List ℕ := [1048573, 1048447, 37591, 13183] ++ x51500.tail
def y48181 : List ℕ := [786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207] ++ y51500.tail

set_option maxHeartbeats 0 in
theorem c48181 : searchAt [] x48181 y48181 1048573 = true := by
  decide +kernel

theorem d48181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48181 y48181 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c48181

def x47132 : List ℕ := 563663 :: x48181.drop 2
def y47132 : List ℕ := y48181.drop 2

set_option maxHeartbeats 0 in
theorem c47132 : searchAt [] x47132 y47132 563663 = true := by
  decide +kernel

theorem d47132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47132 y47132 563663 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c47132

def x47065 : List ℕ := 528383 :: x47132.tail
def y47065 : List ℕ := y47132.tail

set_option maxHeartbeats 0 in
theorem c47065 : searchAt [] x47065 y47065 528383 = true := by
  decide +kernel

theorem d47065 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47065 y47065 528383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c47065

def x47049 : List ℕ := x47132.tail
def y47049 : List ℕ := y47132.drop 7

set_option maxHeartbeats 0 in
theorem c47049 : searchAt [(x48181, y48181, 1048573), (x47132, y47132, 563663), (x47065, y47065, 528383)] x47049 y47049 37591 = true := by
  decide +kernel

theorem d47049 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47049 y47049 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d48181 C
    · exact d47132 C
    · exact d47065 C
    ) _ _ _ _ (by norm_num) c47049

def x47041 : List ℕ := x47049.tail
def y47041 : List ℕ := y51500.tail

set_option maxHeartbeats 0 in
theorem c47041 : searchAt [(x47049, y47049, 37591)] x47041 y47041 13183 = true := by
  decide +kernel

theorem d47041 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47041 y47041 13183 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d47049 C
    ) _ _ _ _ (by norm_num) c47041

def x47040 : List ℕ := x51500.tail
def y47040 : List ℕ := y47041

set_option maxHeartbeats 0 in
theorem c47040 : searchAt [(x52046, y52046, 37591), (x51500, y51500, 14207), (x47041, y47041, 13183)] x47040 y47040 11743 = true := by
  decide +kernel

theorem d47040 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47040 y47040 11743 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d52046 C
    · exact d51500 C
    · exact d47041 C
    ) _ _ _ _ (by norm_num) c47040

def x44481 : List ℕ := [262111, 11743, 9887] ++ x47040.tail
def y44481 : List ℕ := [37591, 16381] ++ y47041.tail

set_option maxHeartbeats 0 in
theorem c44481 : searchAt [] x44481 y44481 262111 = true := by
  decide +kernel

theorem d44481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44481 y44481 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c44481

def x44471 : List ℕ := x44481.drop 2
def y44471 : List ℕ := y47041.tail

set_option maxHeartbeats 0 in
theorem c44471 : searchAt [(x44481, y44481, 262111)] x44471 y44471 9887 = true := by
  decide +kernel

theorem d44471 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44471 y44471 9887 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d44481 C
    ) _ _ _ _ (by norm_num) c44471

def x42640 : List ℕ := [79103, 18793, 9397] ++ x47040.tail
def y42640 : List ℕ := [66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887] ++ y44471.tail

set_option maxHeartbeats 0 in
theorem c42640 : searchAt [] x42640 y42640 79103 = true := by
  decide +kernel

theorem d42640 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42640 y42640 79103 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c42640

def x41987 : List ℕ := 66047 :: x42640.tail
def y41987 : List ℕ := y42640.tail

set_option maxHeartbeats 0 in
theorem c41987 : searchAt [] x41987 y41987 66047 = true := by
  decide +kernel

theorem d41987 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41987 y41987 66047 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c41987

def x41376 : List ℕ := 53147 :: x42640.tail
def y41376 : List ℕ := y41987.tail

set_option maxHeartbeats 0 in
theorem c41376 : searchAt [] x41376 y41376 53147 = true := by
  decide +kernel

theorem d41376 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41376 y41376 53147 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c41376

def x41128 : List ℕ := 39551 :: x42640.tail
def y41128 : List ℕ := y41376.tail

set_option maxHeartbeats 0 in
theorem c41128 : searchAt [] x41128 y41128 39551 = true := by
  decide +kernel

theorem d41128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41128 y41128 39551 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c41128

def x40129 : List ℕ := 33023 :: x42640.tail
def y40129 : List ℕ := y41128.tail

set_option maxHeartbeats 0 in
theorem c40129 : searchAt [] x40129 y40129 33023 = true := by
  decide +kernel

theorem d40129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40129 y40129 33023 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c40129

def x39767 : List ℕ := 16381 :: x42640.drop 2
def y39767 : List ℕ := y42640.drop 6

set_option maxHeartbeats 0 in
theorem c39767 : searchAt [] x39767 y39767 16381 = true := by
  decide +kernel

theorem d39767 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39767 y39767 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c39767

def x37362 : List ℕ := [524221, 262111, 13183] ++ x39767.tail
def y37362 : List ℕ := [504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381] ++ y39767.tail

set_option maxHeartbeats 0 in
theorem c37362 : searchAt [] x37362 y37362 524221 = true := by
  decide +kernel

theorem d37362 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37362 y37362 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c37362

def x36453 : List ℕ := x37362.tail
def y36453 : List ℕ := y37362.drop 2

set_option maxHeartbeats 0 in
theorem c36453 : searchAt [(x37362, y37362, 524221)] x36453 y36453 262111 = true := by
  decide +kernel

theorem d36453 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36453 y36453 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d37362 C
    ) _ _ _ _ (by norm_num) c36453

def x35827 : List ℕ := x36453.tail
def y35827 : List ℕ := y39767.tail

set_option maxHeartbeats 0 in
theorem c35827 : searchAt [(x36453, y36453, 262111)] x35827 y35827 13183 = true := by
  decide +kernel

theorem d35827 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35827 y35827 13183 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d36453 C
    ) _ _ _ _ (by norm_num) c35827

def x35822 : List ℕ := x39767.tail
def y35822 : List ℕ := y44471.tail

set_option maxHeartbeats 0 in
theorem c35822 : searchAt [(x42640, y42640, 79103), (x41987, y41987, 66047), (x41376, y41376, 53147), (x41128, y41128, 39551), (x40129, y40129, 33023), (x39767, y39767, 16381), (x35827, y35827, 13183)] x35822 y35822 9397 = true := by
  decide +kernel

theorem d35822 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35822 y35822 9397 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d42640 C
    · exact d41987 C
    · exact d41376 C
    · exact d41128 C
    · exact d40129 C
    · exact d39767 C
    · exact d35827 C
    ) _ _ _ _ (by norm_num) c35822

def x33481 : List ℕ := [210943, 75181, 37591, 35227, 8807] ++ x47040.tail
def y33481 : List ℕ := [26161, 16381, 13183, 9397] ++ y35822.tail

set_option maxHeartbeats 0 in
theorem c33481 : searchAt [] x33481 y33481 210943 = true := by
  decide +kernel

theorem d33481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33481 y33481 210943 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c33481

def x33293 : List ℕ := 26161 :: x33481.drop 4
def y33293 : List ℕ := y33481.tail

set_option maxHeartbeats 0 in
theorem c33293 : searchAt [] x33293 y33293 26161 = true := by
  decide +kernel

theorem d33293 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33293 y33293 26161 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c33293

def x33195 : List ℕ := 16381 :: x33293.tail
def y33195 : List ℕ := y33293.tail

set_option maxHeartbeats 0 in
theorem c33195 : searchAt [] x33195 y33195 16381 = true := by
  decide +kernel

theorem d33195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33195 y33195 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c33195

def x31981 : List ℕ := 13183 :: x33293.tail
def y31981 : List ℕ := y33195.tail

set_option maxHeartbeats 0 in
theorem c31981 : searchAt [] x31981 y31981 13183 = true := by
  decide +kernel

theorem d31981 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31981 y31981 13183 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31981

def x31979 : List ℕ := 9397 :: x33293.tail
def y31979 : List ℕ := y35822.tail

set_option maxHeartbeats 0 in
theorem c31979 : searchAt [] x31979 y31979 9397 = true := by
  decide +kernel

theorem d31979 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31979 y31979 9397 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31979

def x31978 : List ℕ := x33293.tail
def y31978 : List ℕ := y31979

set_option maxHeartbeats 0 in
theorem c31978 : searchAt [(x33481, y33481, 210943), (x33293, y33293, 26161), (x33195, y33195, 16381), (x31981, y31981, 13183), (x31979, y31979, 9397)] x31978 y31978 8807 = true := by
  decide +kernel

theorem d31978 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31978 y31978 8807 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d33481 C
    · exact d33293 C
    · exact d33195 C
    · exact d31981 C
    · exact d31979 C
    ) _ _ _ _ (by norm_num) c31978

def x31977 : List ℕ := x47040.tail
def y31977 : List ℕ := y31979

set_option maxHeartbeats 0 in
theorem c31977 : searchAt [(x57899, y57899, 16381), (x47040, y47040, 11743), (x44471, y44471, 9887), (x35822, y35822, 9397), (x31978, y31978, 8807)] x31977 y31977 8191 = true := by
  decide +kernel

theorem d31977 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31977 y31977 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d57899 C
    · exact d47040 C
    · exact d44471 C
    · exact d35822 C
    · exact d31978 C
    ) _ _ _ _ (by norm_num) c31977

def x31065 : List ℕ := 7621 :: x31977.tail
def y31065 : List ℕ := y31979.tail

set_option maxHeartbeats 0 in
theorem c31065 : searchAt [] x31065 y31065 7621 = true := by
  decide +kernel

theorem d31065 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31065 y31065 7621 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31065

def x28648 : List ℕ := [210943, 28411, 8191, 7103] ++ x31977.tail
def y28648 : List ℕ := [56821, 26161, 16381, 13183, 11743] ++ y31065.tail

set_option maxHeartbeats 0 in
theorem c28648 : searchAt [] x28648 y28648 210943 = true := by
  decide +kernel

theorem d28648 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28648 y28648 210943 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c28648

def x27948 : List ℕ := 26161 :: x28648.drop 2
def y27948 : List ℕ := y28648.drop 2

set_option maxHeartbeats 0 in
theorem c27948 : searchAt [] x27948 y27948 26161 = true := by
  decide +kernel

theorem d27948 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27948 y27948 26161 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c27948

def x27940 : List ℕ := x27948.tail
def y27940 : List ℕ := y31065.tail

set_option maxHeartbeats 0 in
theorem c27940 : searchAt [(x28648, y28648, 210943), (x27948, y27948, 26161)] x27940 y27940 8191 = true := by
  decide +kernel

theorem d27940 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27940 y27940 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d28648 C
    · exact d27948 C
    ) _ _ _ _ (by norm_num) c27940

def x27939 : List ℕ := x27940.tail
def y27939 : List ℕ := y27940

set_option maxHeartbeats 0 in
theorem c27939 : searchAt [(x27940, y27940, 8191)] x27939 y27939 7103 = true := by
  decide +kernel

theorem d27939 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27939 y27939 7103 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d27940 C
    ) _ _ _ _ (by norm_num) c27939

def x25197 : List ℕ := [404113, 49141, 24571, 11743, 6143] ++ x31977.tail
def y25197 : List ℕ := [210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621] ++ y27940.tail

set_option maxHeartbeats 0 in
theorem c25197 : searchAt [] x25197 y25197 404113 = true := by
  decide +kernel

theorem d25197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25197 y25197 404113 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c25197

def x25189 : List ℕ := x25197.tail
def y25189 : List ℕ := y25197.drop 2

set_option maxHeartbeats 0 in
theorem c25189 : searchAt [(x25197, y25197, 404113)] x25189 y25189 49141 = true := by
  decide +kernel

theorem d25189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25189 y25189 49141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d25197 C
    ) _ _ _ _ (by norm_num) c25189

def x24064 : List ℕ := 9397 :: x25197.drop 4
def y24064 : List ℕ := y25197.drop 6

set_option maxHeartbeats 0 in
theorem c24064 : searchAt [] x24064 y24064 9397 = true := by
  decide +kernel

theorem d24064 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24064 y24064 9397 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c24064

def x20516 : List ℕ := [1572607, 37591, 8191] ++ x24064.tail
def y20516 : List ℕ := [1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397] ++ y24064.tail

set_option maxHeartbeats 0 in
theorem c20516 : searchAt [] x20516 y20516 1572607 = true := by
  decide +kernel

theorem d20516 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20516 y20516 1572607 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c20516

def x19801 : List ℕ := 1209631 :: x20516.tail
def y19801 : List ℕ := y20516.tail

set_option maxHeartbeats 0 in
theorem c19801 : searchAt [] x19801 y19801 1209631 = true := by
  decide +kernel

theorem d19801 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19801 y19801 1209631 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c19801

def x18017 : List ℕ := [25161727, 1048573] ++ x20516.tail
def y18017 : List ℕ := [6749383, 4811647, 4194271, 2019967, 1572607, 1209631] ++ y19801.tail

set_option maxHeartbeats 0 in
theorem c18017 : searchAt [] x18017 y18017 25161727 = true := by
  decide +kernel

theorem d18017 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18017 y18017 25161727 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c18017

def x18000 : List ℕ := x18017.tail
def y18000 : List ℕ := y19801.tail

set_option maxHeartbeats 0 in
theorem c18000 : searchAt [(x18017, y18017, 25161727)] x18000 y18000 1048573 = true := by
  decide +kernel

theorem d18000 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18000 y18000 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d18017 C
    ) _ _ _ _ (by norm_num) c18000

def x16360 : List ℕ := [16777183, 1048447] ++ x20516.tail
def y16360 : List ℕ := [4811647, 4194271, 2096893, 2019967, 1572607, 1209631, 1048573] ++ y18000.tail

set_option maxHeartbeats 0 in
theorem c16360 : searchAt [] x16360 y16360 16777183 = true := by
  decide +kernel

theorem d16360 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16360 y16360 16777183 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c16360

def x16341 : List ℕ := x16360.tail
def y16341 : List ℕ := y18000.tail

set_option maxHeartbeats 0 in
theorem c16341 : searchAt [(x16360, y16360, 16777183)] x16341 y16341 1048447 = true := by
  decide +kernel

theorem d16341 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16341 y16341 1048447 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d16360 C
    ) _ _ _ _ (by norm_num) c16341

def x16326 : List ℕ := x20516.tail
def y16326 : List ℕ := y20516.drop 8

set_option maxHeartbeats 0 in
theorem c16326 : searchAt [(x20516, y20516, 1572607), (x19801, y19801, 1209631), (x18000, y18000, 1048573), (x16341, y16341, 1048447)] x16326 y16326 37591 = true := by
  decide +kernel

theorem d16326 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16326 y16326 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d20516 C
    · exact d19801 C
    · exact d18000 C
    · exact d16341 C
    ) _ _ _ _ (by norm_num) c16326

def x16311 : List ℕ := x16326.tail
def y16311 : List ℕ := y24064.tail

set_option maxHeartbeats 0 in
theorem c16311 : searchAt [(x16326, y16326, 37591)] x16311 y16311 8191 = true := by
  decide +kernel

theorem d16311 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16311 y16311 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d16326 C
    ) _ _ _ _ (by norm_num) c16311

def x16111 : List ℕ := x24064.tail
def y16111 : List ℕ := y27940.tail

set_option maxHeartbeats 0 in
theorem c16111 : searchAt [(x25189, y25189, 49141), (x24064, y24064, 9397), (x16311, y16311, 8191)] x16111 y16111 6143 = true := by
  decide +kernel

theorem d16111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16111 y16111 6143 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d25189 C
    · exact d24064 C
    · exact d16311 C
    ) _ _ _ _ (by norm_num) c16111

def x15719 : List ℕ := 4127 :: x31977.tail
def y15719 : List ℕ := y47041.drop 8

set_option maxHeartbeats 0 in
theorem c15719 : searchAt [] x15719 y15719 4127 = true := by
  decide +kernel

theorem d15719 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15719 y15719 4127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c15719

def x15695 : List ℕ := 443 :: x31977.tail
def y15695 : List ℕ := [383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c15695 : searchAt [] x15695 y15695 443 = true := by
  decide +kernel

theorem d15695 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15695 y15695 443 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c15695

def x15693 : List ℕ := 383 :: x31977.tail
def y15693 : List ℕ := y15695.tail

set_option maxHeartbeats 0 in
theorem c15693 : searchAt [] x15693 y15693 383 = true := by
  decide +kernel

theorem d15693 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15693 y15693 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c15693

def x15691 : List ℕ := 257 :: x31977.tail
def y15691 : List ℕ := y15693.tail

set_option maxHeartbeats 0 in
theorem c15691 : searchAt [] x15691 y15691 257 = true := by
  decide +kernel

theorem d15691 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15691 y15691 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c15691

def x15690 : List ℕ := x31977.tail
def y15690 : List ℕ := y15691

set_option maxHeartbeats 0 in
theorem c15690 : searchAt [(x31977, y31977, 8191), (x31065, y31065, 7621), (x27939, y27939, 7103), (x16111, y16111, 6143), (x15719, y15719, 4127), (x15695, y15695, 443), (x15693, y15693, 383), (x15691, y15691, 257)] x15690 y15690 253 = true := by
  decide +kernel

theorem d15690 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15690 y15690 253 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d31977 C
    · exact d31065 C
    · exact d27939 C
    · exact d16111 C
    · exact d15719 C
    · exact d15695 C
    · exact d15693 C
    · exact d15691 C
    ) _ _ _ _ (by norm_num) c15690

def x10639 : List ℕ := [12855967, 6267367, 4194271, 783421, 391711, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73] ++ x57911.drop 8
def y10639 : List ℕ := [4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c10639 : searchAt [] x10639 y10639 12855967 = true := by
  decide +kernel

theorem d10639 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10639 y10639 12855967 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c10639

def x10637 : List ℕ := x10639.tail
def y10637 : List ℕ := y10639

set_option maxHeartbeats 0 in
theorem c10637 : searchAt [(x10639, y10639, 12855967)] x10637 y10637 6267367 = true := by
  decide +kernel

theorem d10637 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10637 y10637 6267367 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d10639 C
    ) _ _ _ _ (by norm_num) c10637

def x10517 : List ℕ := x10639.drop 8
def y10517 : List ℕ := y10639.drop 6

set_option maxHeartbeats 0 in
theorem c10517 : searchAt [(x10637, y10637, 6267367)] x10517 y10517 9343 = true := by
  decide +kernel

theorem d10517 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10517 y10517 9343 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d10637 C
    ) _ _ _ _ (by norm_num) c10517

def x9621 : List ℕ := 7591 :: x10517.drop 2
def y9621 : List ℕ := y10517.tail

set_option maxHeartbeats 0 in
theorem c9621 : searchAt [] x9621 y9621 7591 = true := by
  decide +kernel

theorem d9621 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9621 y9621 7591 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c9621

def x7540 : List ℕ := [12553, 12241, 8191, 6277] ++ x9621.tail
def y7540 : List ℕ := 11743 :: y9621.tail

set_option maxHeartbeats 0 in
theorem c7540 : searchAt [] x7540 y7540 12553 = true := by
  decide +kernel

theorem d7540 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7540 y7540 12553 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c7540

def x6896 : List ℕ := x7540.drop 3
def y6896 : List ℕ := y9621.tail

set_option maxHeartbeats 0 in
theorem c6896 : searchAt [(x7540, y7540, 12553)] x6896 y6896 6277 = true := by
  decide +kernel

theorem d6896 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6896 y6896 6277 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d7540 C
    ) _ _ _ _ (by norm_num) c6896

def x6060 : List ℕ := 1663 :: x9621.drop 3
def y6060 : List ℕ := y6896.tail

set_option maxHeartbeats 0 in
theorem c6060 : searchAt [] x6060 y6060 1663 = true := by
  decide +kernel

theorem d6060 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6060 y6060 1663 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c6060

def x6059 : List ℕ := x6060.tail
def y6059 : List ℕ := y6060

set_option maxHeartbeats 0 in
theorem c6059 : searchAt [(x10517, y10517, 9343), (x9621, y9621, 7591), (x6896, y6896, 6277), (x6060, y6060, 1663)] x6059 y6059 1531 = true := by
  decide +kernel

theorem d6059 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6059 y6059 1531 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d10517 C
    · exact d9621 C
    · exact d6896 C
    · exact d6060 C
    ) _ _ _ _ (by norm_num) c6059

def x2532 : List ℕ := [4194271, 2096893, 1048447, 98047, 9343, 8191, 733] ++ x6059.tail
def y2532 : List ℕ := [1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117] ++ y9621.drop 4

set_option maxHeartbeats 0 in
theorem c2532 : searchAt [] x2532 y2532 4194271 = true := by
  decide +kernel

theorem d2532 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2532 y2532 4194271 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c2532

def x2131 : List ℕ := x2532.drop 3
def y2131 : List ℕ := y2532.drop 7

set_option maxHeartbeats 0 in
theorem c2131 : searchAt [(x2532, y2532, 4194271)] x2131 y2131 98047 = true := by
  decide +kernel

theorem d2131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2131 y2131 98047 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2532 C
    ) _ _ _ _ (by norm_num) c2131

def x1473 : List ℕ := 6277 :: x2532.drop 6
def y1473 : List ℕ := y2131.drop 5

set_option maxHeartbeats 0 in
theorem c1473 : searchAt [] x1473 y1473 6277 = true := by
  decide +kernel

theorem d1473 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1473 y1473 6277 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c1473

def x1463 : List ℕ := x1473.tail
def y1463 : List ℕ := y9621.drop 4

set_option maxHeartbeats 0 in
theorem c1463 : searchAt [(x2131, y2131, 98047), (x1473, y1473, 6277)] x1463 y1463 733 = true := by
  decide +kernel

theorem d1463 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1463 y1463 733 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2131 C
    · exact d1473 C
    ) _ _ _ _ (by norm_num) c1463

def x20 : List ℕ := 257 :: x9621.drop 5
def y20 : List ℕ := y9621.drop 6

set_option maxHeartbeats 0 in
theorem c20 : searchAt [] x20 y20 257 = true := by
  decide +kernel

theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c20

def x12 : List ℕ := x20.tail
def y12 : List ℕ := y20.drop 3

set_option maxHeartbeats 0 in
theorem c12 : searchAt [(x6059, y6059, 1531), (x1463, y1463, 733), (x20, y20, 257)] x12 y12 73 = true := by
  decide +kernel

theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 73 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d6059 C
    · exact d1463 C
    · exact d20 C
    ) _ _ _ _ (by norm_num) c12

def x9 : List ℕ := x12.tail
def y9 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c9 : searchAt [(x15690, y15690, 253), (x12, y12, 73)] x9 y9 43 = true := by
  decide +kernel

theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d15690 C
    · exact d12 C
    ) _ _ _ _ (by norm_num) c9

def x8 : List ℕ := x9.tail
def y8 : List ℕ := y9

set_option maxHeartbeats 0 in
theorem c8 : searchAt [(x67931, y67931, 103), (x63354, y63354, 47), (x9, y9, 43)] x8 y8 37 = true := by
  decide +kernel

theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d67931 C
    · exact d63354 C
    · exact d9 C
    ) _ _ _ _ (by norm_num) c8

def x6 : List ℕ := x8.tail
def y6 : List ℕ := y9

set_option maxHeartbeats 0 in
theorem c6 : searchAt [(x73200, y73200, 47), (x8, y8, 37)] x6 y6 19 = true := by
  decide +kernel

theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 19 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d73200 C
    · exact d8 C
    ) _ _ _ _ (by norm_num) c6

def x4 : List ℕ := x9.drop 4
def y4 : List ℕ := y9

set_option maxHeartbeats 0 in
theorem c4 : searchAt [(x6, y6, 19)] x4 y4 11 = true := by
  decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 11 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d6 C
    ) _ _ _ _ (by norm_num) c4

def x0 : List ℕ := [524287, 131071, 367, 23, 31, 61]
def y0 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c0 : searchAt [(x4, y4, 11)] x0 y0 3 = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d4 C
    ) _ _ _ _ (by norm_num) c0

-- Section 8. The step.

/-- A number that is `2` modulo `3` has a prime factor that is `2` modulo `3`. -/
theorem prime_two_mod_three : ∀ n : ℕ, n % 3 = 2 → ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpd⟩ : ∃ p, p.Prime ∧ p ∣ n := ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
    by_cases h2 : p % 3 = 2
    · exact ⟨p, hp, hpd, h2⟩
    · obtain ⟨k, hk⟩ := hpd
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have h3 : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans ⟨k, hk⟩
        omega
      have hp3 : p % 3 = 1 := by omega
      have hk3 : k % 3 = 2 := by
        have e : n % 3 = (p % 3) * (k % 3) % 3 := by rw [hk, Nat.mul_mod]
        rw [hp3] at e
        omega
      have hklt : k < n := by
        have h2le := hp.two_le
        have hk0 : 0 < k := by omega
        nlinarith
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hklt hk3
      exact ⟨q, hq, hqk.trans ⟨p, by rw [hk, mul_comm]⟩, hq3⟩

/-- A prime `q` dividing `2 ^ a + 1` with `2 ^ k ∣ a` has `2 ^ (k + 1) ≤ q - 1` (the order of `2 ^ (a / 2 ^ k)`
modulo `q` is `2 ^ (k + 1)`). -/
theorem order_bound {q k a : ℕ} (hp : q.Prime) (hq : 2 < q) (power : 2 ^ k ∣ a)
    (root : q ∣ 2 ^ a + 1) : 2 ^ (k + 1) ≤ q - 1 := by
  have hf : Fact q.Prime := ⟨hp⟩
  obtain ⟨t, rfl⟩ := power
  have neg : (-1 : ZMod q) ≠ 1 := by
    intro e
    have two : (2 : ZMod q) = 0 := by linear_combination -e
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast two)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) h2)
  have negative : ((2 : ZMod q) ^ t) ^ (2 ^ k) = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ q).mpr root
    push_cast at zero
    rw [← pow_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left zero
  have ord : orderOf ((2 : ZMod q) ^ t) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := k) (by rw [negative]; exact neg)
      (by rw [pow_succ (2 : ℕ), pow_mul, negative]; norm_num)
  have ne : (2 : ZMod q) ^ t ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by positivity)] at negative
    exact one_ne_zero (neg_eq_zero.mp negative.symm)
  exact Nat.le_of_dvd (by omega) (ord ▸ ZMod.orderOf_dvd_card_sub_one ne)

/-- The reserved prime: a prime `q ≡ 2 (mod 3)` of `2 ^ m + 1`, a simple prime above `Bnd`. -/
theorem reserved {P : Finset ℕ} {m : ℕ}
    (S2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (hm : 64 ≤ m) (hlev : 2 ^ 44 ∣ m) : ∃ q ∈ P, Bnd < q ∧ 3 ∣ q + 1 := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hev : 2 ∣ m := (dvd_pow_self 2 (by norm_num : 44 ≠ 0)).trans hlev
  obtain ⟨k, hk⟩ := hev
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨q, hq, hqd, hq3⟩ := prime_two_mod_three _ hmod
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m ≠ 0))).mp hqd
    norm_num at h1
  have hq3' : q ≠ 3 := by
    rintro rfl
    omega
  have hqP := S2 q hq hq2 (hn3 hq3') hqd
  have hqB := order_bound hq (by have := hq.two_le; omega) hlev hqd
  refine ⟨q, hqP, ?_, ?_⟩
  · unfold Bnd
    norm_num at hqB ⊢
    omega
  · omega

set_option maxHeartbeats 4000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨63, fun n h hS he hlev0 _hx c367 c5503 c131071 c524287 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h367P : 367 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c367, h.2.ne'⟩⟩, by decide⟩
  have h5503P : 5503 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hm => c5503 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2)
  have h131071P : 131071 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c131071, h.2.ne'⟩⟩, by decide⟩
  have h524287P : 524287 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c524287, h.2.ne'⟩⟩, by decide⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h367P h5503P h131071P h524287P
  generalize padicValNat 2 n = m at E hm hlev0
  have hlev : 2 ^ 44 ∣ m := hlev0
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 367 h367P (by norm_num)
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 6 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, show (3 : ℕ) ^ 5 * 3 = 3 ^ 6 by norm_num]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have hres := reserved S2 hm hlev
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      res := hres
      hm := hm }
  refine d0 C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [y0, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact h5503P
    · exact h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_even_v44_R1_H2_R1_H2_R1_case1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_z3_e5_even_v44_R1_H2_R1_H2_R1_case1.step_proof
