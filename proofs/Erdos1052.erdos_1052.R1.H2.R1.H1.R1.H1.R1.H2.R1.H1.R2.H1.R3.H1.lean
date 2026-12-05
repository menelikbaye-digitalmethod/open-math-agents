import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

/-!
After stripping the six forced simple primes in the exponent-eleven branch,
a finite search over increasing prime supports verifies that 5 and 11 occur
and that at least two of 19, 23 and 31 occur. The search closes a branch using
the abundance available in its unresolved prime paths.

The frontier machinery is adapted from @aroth01's exponent-five proof,
using the prime-path bounds of @Jwolf52's reductions and the stripped
balance from @npnelson's reduction.
-/

namespace OMA.P_Erdos1052_z3_e11_stripped_sieve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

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
  X.filter (fun c => c != 7 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 7 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 9).filter (fun j => (3 ^ j * S) % 3 ^ 9 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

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
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 6561 * Pi) (8192 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 9 == 0 then 0 else
  if (3 ^ 2 * S) % 3 ^ 9 == 0 then 1 else
  if (3 ^ 3 * S) % 3 ^ 9 == 0 then 2 else
  if (3 ^ 4 * S) % 3 ^ 9 == 0 then 3 else
  if (3 ^ 5 * S) % 3 ^ 9 == 0 then 4 else
  if (3 ^ 6 * S) % 3 ^ 9 == 0 then 5 else
  if (3 ^ 7 * S) % 3 ^ 9 == 0 then 6 else
  if (3 ^ 8 * S) % 3 ^ 9 == 0 then 7 else 8

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 12 + 1) * 8192 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 12 * 6561 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

def good (P : Finset ℕ) : Prop :=
  5 ∈ P ∧ 11 ∈ P ∧ (19 ∈ P ∨ 23 ∈ P) ∧ (19 ∈ P ∨ 31 ∈ P) ∧ (23 ∈ P ∨ 31 ∈ P)

def goodB (X : List ℕ) : Bool :=
  memB 5 X && memB 11 X && ((memB 19 X && memB 23 X) ||
    (memB 19 X && memB 31 X) || (memB 23 X && memB 31 X))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 8192 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 6561 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc7 : ∀ p ∈ P, ¬ 7 ∣ p + 1
  led : ¬ 3 ^ 9 ∣ ∏ p ∈ P, (p + 1)
  hm : 12 ≤ m
  bad : ¬ good P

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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h7 : c ≠ 7)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h7, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 7 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 7 && X.all (fun x => (x + 1) % c != 0))) X := by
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 9 ∣ 3 ^ a * s) : 3 ^ 9 ∣ 3 ^ b * s :=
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
    refine mem_opens hcX (fun e => C.hc7 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 9 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 9 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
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
  have hled : ¬ 3 ^ 9 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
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
  have key : 2 ^ (m + 1) * 6561 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 8192 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 6561 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 6561 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (8192 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (8192 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 8192 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 8192 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 6561 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 12 + 1) * 8192 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 12 * 6561 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 12) * (8192 / 6561) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 12) * (8192 / 6561) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 12 + 1) * 8192 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 12 * 6561 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  change (2 ^ 12 + 1) * 8192 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 12 * 6561 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
    refine mem_opens hcX (fun e => C.hc7 q hqP (e ▸ (hg q).1))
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
  have hledB : ¬ 3 ^ 9 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7 h8
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h8))
    · exact pow_mul_dvd (by omega : 9 ≤ _) (Dvd.intro _ rfl)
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
  have hm12 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 12 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 12) * (8192 / 6561) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) ≤ (1 + 1 / (2 : ℚ) ^ 12) * (8192 / 6561) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 12) * (8192 / 6561) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

theorem good_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hg : goodB X = true) : False := by
  simp only [goodB, Bool.and_eq_true, Bool.or_eq_true, memB_iff] at hg
  obtain ⟨⟨h5, h11⟩, (⟨h19, h23⟩ | ⟨h19, h31⟩) | ⟨h23, h31⟩⟩ := hg
  · exact C.bad ⟨h.1 5 h5, h.1 11 h11, Or.inl (h.1 19 h19), Or.inl (h.1 19 h19), Or.inl (h.1 23 h23)⟩
  · exact C.bad ⟨h.1 5 h5, h.1 11 h11, Or.inl (h.1 19 h19), Or.inl (h.1 19 h19), Or.inr (h.1 31 h31)⟩
  · exact C.bad ⟨h.1 5 h5, h.1 11 h11, Or.inr (h.1 23 h23), Or.inr (h.1 31 h31), Or.inl (h.1 23 h23)⟩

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
    goodB X || upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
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
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact good_kill C hs h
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
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
def searchAt (holes : List (List ℕ × List ℕ × ℕ)) (f : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  search holes f X Y N (opens X) (succProd X) X.prod (cands X N)

/-- A chunk with no holes needs no closure assumptions. -/
theorem no_holes {P : Finset ℕ} :
    ∀ X Y N, (X, Y, N) ∈ ([] : List (List ℕ × List ℕ × ℕ)) → St P X Y N → False :=
  fun _ _ _ hmem => absurd hmem List.not_mem_nil

/-- Soundness of one evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

def x0 : List ℕ := [71, 53, 47, 43, 37, 19, 11, 5]
def y0 : List ℕ := [211, 127, 73, 31, 23, 2, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c0 : searchAt [] 4 x0 y0 281 = true := by
  decide +kernel
theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c0

def x1 : List ℕ := [281, 211, 127, 73] ++ x0.tail
def y1 : List ℕ := [383, 257, 191, 71] ++ y0.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c1 : searchAt [] 5 x1 y1 281 = true := by
  decide +kernel
theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c1

def x2 : List ℕ := x1.tail
def y2 : List ℕ := 281 :: y1.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c2 : searchAt [] 10 x2 y2 211 = true := by
  decide +kernel
theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c2

def x3 : List ℕ := x2.tail
def y3 : List ℕ := 211 :: y1.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c3 : searchAt [] 11 x3 y3 127 = true := by
  decide +kernel
theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c3

def x4 : List ℕ := 317 :: x3.tail
def y4 : List ℕ := [563, 383, 281, 257, 211, 191, 127] ++ y1.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c4 : searchAt [] 2 x4 y4 633 = true := by
  decide +kernel
theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 633 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c4

def x5 : List ℕ := x3.tail
def y5 : List ℕ := 317 :: y4.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c5 : searchAt [] 5 x5 y5 289 = true := by
  decide +kernel
theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 289 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c5

def x6 : List ℕ := x5
def y6 : List ℕ := 127 :: y1.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c6 : searchAt [(x4, y4, 633), (x5, y5, 289)] 13 x6 y6 73 = true := by
  decide +kernel
theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 73 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d4 C
    · exact d5 C
    ) _ _ _ _ (by norm_num) c6

def x7 : List ℕ := 127 :: x0.tail
def y7 : List ℕ := [443, 383, 317, 281, 257, 211, 191, 73] ++ y6.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c7 : searchAt [] 3 x7 y7 253 = true := by
  decide +kernel
theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c7

def x8 : List ℕ := x0.tail
def y8 : List ℕ := [127, 73] ++ y6.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c8 : searchAt [] 11 x8 y8 105 = true := by
  decide +kernel
theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c8

def x9 : List ℕ := x8
def y9 : List ℕ := y8.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c9 : searchAt [(x7, y7, 253), (x8, y8, 105)] 15 x9 y9 53 = true := by
  decide +kernel
theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d7 C
    · exact d8 C
    ) _ _ _ _ (by norm_num) c9

def x10 : List ℕ := x8
def y10 : List ℕ := y6.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c10 : searchAt [(x1, y1, 281), (x2, y2, 211), (x3, y3, 127), (x6, y6, 73), (x9, y9, 53)] 15 x10 y10 53 = true := by
  decide +kernel
theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d1 C
    · exact d2 C
    · exact d3 C
    · exact d6 C
    · exact d9 C
    ) _ _ _ _ (by norm_num) c10

def x11 : List ℕ := [283, 281, 257, 127, 73, 71] ++ x8.tail
def y11 : List ℕ := [191, 107, 53] ++ y0.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c11 : searchAt [] 4 x11 y11 283 = true := by
  decide +kernel
theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c11

def x12 : List ℕ := x11.tail
def y12 : List ℕ := 283 :: y11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c12 : searchAt [] 4 x12 y12 281 = true := by
  decide +kernel
theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c12

def x13 : List ℕ := x12.tail
def y13 : List ℕ := 281 :: y11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c13 : searchAt [] 8 x13 y13 257 = true := by
  decide +kernel
theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c13

def x14 : List ℕ := x13.tail
def y14 : List ℕ := 257 :: y11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c14 : searchAt [] 9 x14 y14 253 = true := by
  decide +kernel
theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c14

def x15 : List ℕ := x14.tail
def y15 : List ℕ := 127 :: y11.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c15 : searchAt [] 12 x15 y15 73 = true := by
  decide +kernel
theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c15

def x16 : List ℕ := [283, 257, 127] ++ x15.tail
def y16 : List ℕ := [563, 443, 383, 281, 191, 107, 73] ++ y11.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c16 : searchAt [] 3 x16 y16 283 = true := by
  decide +kernel
theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c16

def x17 : List ℕ := x16.tail
def y17 : List ℕ := 283 :: y16.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c17 : searchAt [] 5 x17 y17 257 = true := by
  decide +kernel
theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c17

def x18 : List ℕ := x17.tail
def y18 : List ℕ := 257 :: y16.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c18 : searchAt [] 10 x18 y18 253 = true := by
  decide +kernel
theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c18

def x19 : List ℕ := x15.tail
def y19 : List ℕ := 127 :: y17.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c19 : searchAt [] 11 x19 y19 71 = true := by
  decide +kernel
theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c19

def x20 : List ℕ := x19
def y20 : List ℕ := y17.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c20 : searchAt [(x16, y16, 283), (x17, y17, 257), (x18, y18, 253), (x19, y19, 71)] 15 x20 y20 71 = true := by
  decide +kernel
theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 71 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d16 C
    · exact d17 C
    · exact d18 C
    · exact d19 C
    ) _ _ _ _ (by norm_num) c20

def x21 : List ℕ := [191, 127, 73] ++ x8.tail
def y21 : List ℕ := [383, 281, 257, 107, 71] ++ y20.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c21 : searchAt [] 7 x21 y21 381 = true := by
  decide +kernel
theorem d21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21 y21 381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c21

def x22 : List ℕ := x21.tail
def y22 : List ℕ := 191 :: y21.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c22 : searchAt [] 12 x22 y22 127 = true := by
  decide +kernel
theorem d22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22 y22 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c22

def x23 : List ℕ := x22.tail
def y23 : List ℕ := 127 :: y22.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c23 : searchAt [] 11 x23 y23 73 = true := by
  decide +kernel
theorem d23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23 y23 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c23

def x24 : List ℕ := x8.tail
def y24 : List ℕ := 73 :: y21.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c24 : searchAt [] 13 x24 y24 47 = true := by
  decide +kernel
theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c24

def x25 : List ℕ := x24
def y25 : List ℕ := y24.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c25 : searchAt [(x21, y21, 381), (x22, y22, 127), (x23, y23, 73), (x24, y24, 47)] 15 x25 y25 47 = true := by
  decide +kernel
theorem d25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25 y25 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d21 C
    · exact d22 C
    · exact d23 C
    · exact d24 C
    ) _ _ _ _ (by norm_num) c25

def x26 : List ℕ := x24
def y26 : List ℕ := y20.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c26 : searchAt [(x11, y11, 283), (x12, y12, 281), (x13, y13, 257), (x14, y14, 253), (x15, y15, 73), (x20, y20, 71), (x25, y25, 47)] 18 x26 y26 47 = true := by
  decide +kernel
theorem d26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26 y26 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d11 C
    · exact d12 C
    · exact d13 C
    · exact d14 C
    · exact d15 C
    · exact d20 C
    · exact d25 C
    ) _ _ _ _ (by norm_num) c26

def x27 : List ℕ := [73, 71, 53] ++ x0.drop 3
def y27 : List ℕ := [257, 211, 191, 127, 47] ++ y0.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c27 : searchAt [] 4 x27 y27 145 = true := by
  decide +kernel
theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27 y27 145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c27

def x28 : List ℕ := x27.tail
def y28 : List ℕ := 73 :: y27.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c28 : searchAt [] 12 x28 y28 71 = true := by
  decide +kernel
theorem d28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28 y28 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c28

def x29 : List ℕ := [257, 211, 191, 127] ++ x28.tail
def y29 : List ℕ := [443, 421, 383, 107, 73, 71] ++ y28.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c29 : searchAt [] 3 x29 y29 257 = true := by
  decide +kernel
theorem d29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29 y29 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c29

def x30 : List ℕ := x29.tail
def y30 : List ℕ := 257 :: y29.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c30 : searchAt [] 4 x30 y30 211 = true := by
  decide +kernel
theorem d30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30 y30 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c30

def x31 : List ℕ := x30.tail
def y31 : List ℕ := 211 :: y30.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c31 : searchAt [] 5 x31 y31 191 = true := by
  decide +kernel
theorem d31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31 y31 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31

def x32 : List ℕ := x31.tail
def y32 : List ℕ := 191 :: y30.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c32 : searchAt [] 6 x32 y32 127 = true := by
  decide +kernel
theorem d32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32 y32 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c32

def x33 : List ℕ := x28.tail
def y33 : List ℕ := 127 :: y30.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c33 : searchAt [] 7 x33 y33 105 = true := by
  decide +kernel
theorem d33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33 y33 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c33

def x34 : List ℕ := x33
def y34 : List ℕ := y30.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c34 : searchAt [(x29, y29, 257), (x30, y30, 211), (x31, y31, 191), (x32, y32, 127), (x33, y33, 105)] 13 x34 y34 53 = true := by
  decide +kernel
theorem d34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34 y34 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29 C
    · exact d30 C
    · exact d31 C
    · exact d32 C
    · exact d33 C
    ) _ _ _ _ (by norm_num) c34

def x35 : List ℕ := [127, 71] ++ x0.drop 3
def y35 : List ℕ := [107, 73, 53] ++ y28.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c35 : searchAt [] 10 x35 y35 127 = true := by
  decide +kernel
theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35 y35 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c35

def x36 : List ℕ := x35.tail
def y36 : List ℕ := 127 :: y35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c36 : searchAt [] 7 x36 y36 71 = true := by
  decide +kernel
theorem d36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36 y36 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c36

def x37 : List ℕ := x0.drop 3
def y37 : List ℕ := 71 :: y35.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c37 : searchAt [] 11 x37 y37 43 = true := by
  decide +kernel
theorem d37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37 y37 43 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c37

def x38 : List ℕ := x37
def y38 : List ℕ := y37.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c38 : searchAt [(x35, y35, 127), (x36, y36, 71), (x37, y37, 43)] 13 x38 y38 43 = true := by
  decide +kernel
theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38 y38 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d35 C
    · exact d36 C
    · exact d37 C
    ) _ _ _ _ (by norm_num) c38

def x39 : List ℕ := x37
def y39 : List ℕ := y28.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c39 : searchAt [(x27, y27, 145), (x28, y28, 71), (x34, y34, 53), (x38, y38, 43)] 14 x39 y39 43 = true := by
  decide +kernel
theorem d39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39 y39 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d27 C
    · exact d28 C
    · exact d34 C
    · exact d38 C
    ) _ _ _ _ (by norm_num) c39

def x40 : List ℕ := [211, 127, 73, 53, 47] ++ x0.drop 4
def y40 : List ℕ := [197, 191, 131, 71, 43] ++ y0.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c40 : searchAt [] 7 x40 y40 211 = true := by
  decide +kernel
theorem d40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40 y40 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c40

def x41 : List ℕ := x40.tail
def y41 : List ℕ := 211 :: y40
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c41 : searchAt [] 8 x41 y41 127 = true := by
  decide +kernel
theorem d41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41 y41 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c41

def x42 : List ℕ := x41.tail
def y42 : List ℕ := 127 :: y40.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c42 : searchAt [] 11 x42 y42 73 = true := by
  decide +kernel
theorem d42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42 y42 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c42

def x43 : List ℕ := x42.tail
def y43 : List ℕ := 73 :: y42.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c43 : searchAt [] 12 x43 y43 53 = true := by
  decide +kernel
theorem d43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43 y43 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c43

def x44 : List ℕ := [127, 73, 71] ++ x43.tail
def y44 : List ℕ := [197, 191, 131, 107, 53] ++ y40.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c44 : searchAt [] 10 x44 y44 127 = true := by
  decide +kernel
theorem d44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44 y44 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c44

def x45 : List ℕ := x44.tail
def y45 : List ℕ := 127 :: y44.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c45 : searchAt [] 10 x45 y45 73 = true := by
  decide +kernel
theorem d45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45 y45 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c45

def x46 : List ℕ := x45.tail
def y46 : List ℕ := 73 :: y44.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c46 : searchAt [] 12 x46 y46 71 = true := by
  decide +kernel
theorem d46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46 y46 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c46

def x47 : List ℕ := 73 :: x43.tail
def y47 : List ℕ := [263, 197, 191, 131, 127, 107, 71] ++ y46.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c47 : searchAt [] 4 x47 y47 145 = true := by
  decide +kernel
theorem d47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47 y47 145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c47

def x48 : List ℕ := x43.tail
def y48 : List ℕ := [73, 71] ++ y46.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c48 : searchAt [] 12 x48 y48 47 = true := by
  decide +kernel
theorem d48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48 y48 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c48

def x49 : List ℕ := x48
def y49 : List ℕ := y48.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c49 : searchAt [(x47, y47, 145), (x48, y48, 47)] 14 x49 y49 47 = true := by
  decide +kernel
theorem d49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49 y49 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d47 C
    · exact d48 C
    ) _ _ _ _ (by norm_num) c49

def x50 : List ℕ := x48
def y50 : List ℕ := y46.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c50 : searchAt [(x44, y44, 127), (x45, y45, 73), (x46, y46, 71), (x49, y49, 47)] 15 x50 y50 47 = true := by
  decide +kernel
theorem d50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50 y50 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d44 C
    · exact d45 C
    · exact d46 C
    · exact d49 C
    ) _ _ _ _ (by norm_num) c50

def x51 : List ℕ := [131, 127, 73, 53] ++ x0.drop 4
def y51 : List ℕ := [211, 191, 107, 71, 47] ++ y50.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c51 : searchAt [] 2 x51 y51 261 = true := by
  decide +kernel
theorem d51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51 y51 261 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c51

def x52 : List ℕ := x51.tail
def y52 : List ℕ := 131 :: y51.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c52 : searchAt [] 8 x52 y52 127 = true := by
  decide +kernel
theorem d52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52 y52 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c52

def x53 : List ℕ := x52.tail
def y53 : List ℕ := 127 :: y52.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c53 : searchAt [] 9 x53 y53 73 = true := by
  decide +kernel
theorem d53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53 y53 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c53

def x54 : List ℕ := x53.tail
def y54 : List ℕ := 73 :: y51.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c54 : searchAt [] 12 x54 y54 53 = true := by
  decide +kernel
theorem d54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54 y54 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c54

def x55 : List ℕ := [197, 71] ++ x0.drop 4
def y55 : List ℕ := [191, 131, 127, 107, 73, 53] ++ y51.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c55 : searchAt [] 2 x55 y55 197 = true := by
  decide +kernel
theorem d55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55 y55 197 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c55

def x56 : List ℕ := x55.tail
def y56 : List ℕ := 197 :: y55
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c56 : searchAt [] 4 x56 y56 141 = true := by
  decide +kernel
theorem d56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56 y56 141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c56

def x57 : List ℕ := 197 :: x0.drop 4
def y57 : List ℕ := [191, 131, 127, 107, 73, 71, 53] ++ y51.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c57 : searchAt [] 2 x57 y57 197 = true := by
  decide +kernel
theorem d57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57 y57 197 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c57

def x58 : List ℕ := x0.drop 4
def y58 : List ℕ := 197 :: y57
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c58 : searchAt [] 4 x58 y58 145 = true := by
  decide +kernel
theorem d58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58 y58 145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c58

def x59 : List ℕ := x58
def y59 : List ℕ := [71, 53] ++ y51.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c59 : searchAt [(x57, y57, 197), (x58, y58, 145)] 12 x59 y59 37 = true := by
  decide +kernel
theorem d59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59 y59 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d57 C
    · exact d58 C
    ) _ _ _ _ (by norm_num) c59

def x60 : List ℕ := x58
def y60 : List ℕ := y59.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c60 : searchAt [(x55, y55, 197), (x56, y56, 141), (x59, y59, 37)] 13 x60 y60 37 = true := by
  decide +kernel
theorem d60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60 y60 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d55 C
    · exact d56 C
    · exact d59 C
    ) _ _ _ _ (by norm_num) c60

def x61 : List ℕ := x58
def y61 : List ℕ := y60.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c61 : searchAt [(x51, y51, 261), (x52, y52, 127), (x53, y53, 73), (x54, y54, 53), (x60, y60, 37)] 13 x61 y61 37 = true := by
  decide +kernel
theorem d61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61 y61 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d51 C
    · exact d52 C
    · exact d53 C
    · exact d54 C
    · exact d60 C
    ) _ _ _ _ (by norm_num) c61

def x62 : List ℕ := x58
def y62 : List ℕ := y50.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c62 : searchAt [(x40, y40, 211), (x41, y41, 127), (x42, y42, 73), (x43, y43, 53), (x50, y50, 47), (x61, y61, 37)] 15 x62 y62 37 = true := by
  decide +kernel
theorem d62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62 y62 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d40 C
    · exact d41 C
    · exact d42 C
    · exact d43 C
    · exact d50 C
    · exact d61 C
    ) _ _ _ _ (by norm_num) c62

def x63 : List ℕ := [191, 127, 53, 47, 43, 19, 11, 5]
def y63 : List ℕ := [211, 151, 113, 71, 37] ++ y0.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c63 : searchAt [] 7 x63 y63 191 = true := by
  decide +kernel
theorem d63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63 y63 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c63

def x64 : List ℕ := x63.tail
def y64 : List ℕ := 191 :: y63.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c64 : searchAt [] 9 x64 y64 127 = true := by
  decide +kernel
theorem d64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64 y64 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c64

def x65 : List ℕ := x64.tail
def y65 : List ℕ := 127 :: y63.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c65 : searchAt [] 10 x65 y65 105 = true := by
  decide +kernel
theorem d65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65 y65 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c65

def x66 : List ℕ := [191, 71] ++ x65.tail
def y66 : List ℕ := [257, 227, 151, 127, 113, 107, 53] ++ y63.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c66 : searchAt [] 5 x66 y66 191 = true := by
  decide +kernel
theorem d66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66 y66 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c66

def x67 : List ℕ := x66.tail
def y67 : List ℕ := 191 :: y66.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c67 : searchAt [] 5 x67 y67 141 = true := by
  decide +kernel
theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67 y67 141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c67

def x68 : List ℕ := 191 :: x65.tail
def y68 : List ℕ := [227, 151, 127, 113, 107, 71, 53] ++ y63.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c68 : searchAt [] 5 x68 y68 191 = true := by
  decide +kernel
theorem d68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68 y68 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c68

def x69 : List ℕ := x65.tail
def y69 : List ℕ := 191 :: y68.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c69 : searchAt [] 6 x69 y69 185 = true := by
  decide +kernel
theorem d69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69 y69 185 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c69

def x70 : List ℕ := x69
def y70 : List ℕ := [71, 53] ++ y63.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c70 : searchAt [(x68, y68, 191), (x69, y69, 185)] 12 x70 y70 47 = true := by
  decide +kernel
theorem d70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70 y70 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d68 C
    · exact d69 C
    ) _ _ _ _ (by norm_num) c70

def x71 : List ℕ := x69
def y71 : List ℕ := y70.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c71 : searchAt [(x66, y66, 191), (x67, y67, 141), (x70, y70, 47)] 14 x71 y71 47 = true := by
  decide +kernel
theorem d71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71 y71 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d66 C
    · exact d67 C
    · exact d70 C
    ) _ _ _ _ (by norm_num) c71

def x72 : List ℕ := [191, 151, 127, 53] ++ x69.tail
def y72 : List ℕ := [317, 257, 211, 113, 107, 71, 47] ++ y71.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c72 : searchAt [] 3 x72 y72 191 = true := by
  decide +kernel
theorem d72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72 y72 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c72

def x73 : List ℕ := x72.tail
def y73 : List ℕ := 191 :: y72.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c73 : searchAt [] 5 x73 y73 151 = true := by
  decide +kernel
theorem d73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73 y73 151 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c73

def x74 : List ℕ := x73.tail
def y74 : List ℕ := 151 :: y73.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c74 : searchAt [] 6 x74 y74 127 = true := by
  decide +kernel
theorem d74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74 y74 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c74

def x75 : List ℕ := x74.tail
def y75 : List ℕ := 127 :: y73.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c75 : searchAt [] 7 x75 y75 105 = true := by
  decide +kernel
theorem d75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75 y75 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c75

def x76 : List ℕ := [191, 107] ++ x69.tail
def y76 : List ℕ := [151, 127, 113, 71, 53] ++ y73.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c76 : searchAt [] 2 x76 y76 191 = true := by
  decide +kernel
theorem d76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76 y76 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c76

def x77 : List ℕ := x76.tail
def y77 : List ℕ := 191 :: y76
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c77 : searchAt [] 3 x77 y77 107 = true := by
  decide +kernel
theorem d77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77 y77 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c77

def x78 : List ℕ := x69.tail
def y78 : List ℕ := 107 :: y76.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c78 : searchAt [] 9 x78 y78 85 = true := by
  decide +kernel
theorem d78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78 y78 85 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c78

def x79 : List ℕ := x78
def y79 : List ℕ := y76.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c79 : searchAt [(x76, y76, 191), (x77, y77, 107), (x78, y78, 85)] 12 x79 y79 43 = true := by
  decide +kernel
theorem d79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79 y79 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d76 C
    · exact d77 C
    · exact d78 C
    ) _ _ _ _ (by norm_num) c79

def x80 : List ℕ := x78
def y80 : List ℕ := y79.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c80 : searchAt [(x72, y72, 191), (x73, y73, 151), (x74, y74, 127), (x75, y75, 105), (x79, y79, 43)] 14 x80 y80 43 = true := by
  decide +kernel
theorem d80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80 y80 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d72 C
    · exact d73 C
    · exact d74 C
    · exact d75 C
    · exact d79 C
    ) _ _ _ _ (by norm_num) c80

def x81 : List ℕ := [211, 151, 53, 47, 19, 11, 5]
def y81 : List ℕ := [197, 191, 131, 127, 113, 71, 43] ++ y71.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c81 : searchAt [] 2 x81 y81 211 = true := by
  decide +kernel
theorem d81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81 y81 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c81

def x82 : List ℕ := x81.tail
def y82 : List ℕ := 211 :: y81
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c82 : searchAt [] 5 x82 y82 151 = true := by
  decide +kernel
theorem d82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82 y82 151 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c82

def x83 : List ℕ := x82.tail
def y83 : List ℕ := 151 :: y81.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c83 : searchAt [] 5 x83 y83 105 = true := by
  decide +kernel
theorem d83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83 y83 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c83

def x84 : List ℕ := [131, 71] ++ x83.tail
def y84 : List ℕ := [191, 151, 127, 113, 107, 53, 43] ++ y71.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c84 : searchAt [] 4 x84 y84 131 = true := by
  decide +kernel
theorem d84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84 y84 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c84

def x85 : List ℕ := x84.tail
def y85 : List ℕ := 131 :: y84.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c85 : searchAt [] 10 x85 y85 71 = true := by
  decide +kernel
theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85 y85 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c85

def x86 : List ℕ := [151, 127] ++ x83.tail
def y86 : List ℕ := [281, 263, 197, 191, 131, 113, 107, 71] ++ y85.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c86 : searchAt [] 2 x86 y86 301 = true := by
  decide +kernel
theorem d86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86 y86 301 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c86

def x87 : List ℕ := x86.tail
def y87 : List ℕ := 151 :: y86.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c87 : searchAt [] 6 x87 y87 127 = true := by
  decide +kernel
theorem d87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87 y87 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c87

def x88 : List ℕ := x83.tail
def y88 : List ℕ := 127 :: y87.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c88 : searchAt [] 9 x88 y88 93 = true := by
  decide +kernel
theorem d88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88 y88 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c88

def x89 : List ℕ := x88
def y89 : List ℕ := y87.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c89 : searchAt [(x86, y86, 301), (x87, y87, 127), (x88, y88, 93)] 13 x89 y89 47 = true := by
  decide +kernel
theorem d89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89 y89 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d86 C
    · exact d87 C
    · exact d88 C
    ) _ _ _ _ (by norm_num) c89

def x90 : List ℕ := x88
def y90 : List ℕ := y89.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c90 : searchAt [(x84, y84, 131), (x85, y85, 71), (x89, y89, 47)] 15 x90 y90 47 = true := by
  decide +kernel
theorem d90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90 y90 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d84 C
    · exact d85 C
    · exact d89 C
    ) _ _ _ _ (by norm_num) c90

def x91 : List ℕ := [107, 71, 19, 11, 5]
def y91 : List ℕ := [131, 127, 113, 53, 47] ++ y90.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c91 : searchAt [] 5 x91 y91 107 = true := by
  decide +kernel
theorem d91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91 y91 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c91

def x92 : List ℕ := x91.tail
def y92 : List ℕ := 107 :: y91.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c92 : searchAt [] 11 x92 y92 71 = true := by
  decide +kernel
theorem d92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92 y92 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c92

def x93 : List ℕ := x8.drop 4
def y93 : List ℕ := 71 :: y92.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c93 : searchAt [] 12 x93 y93 37 = true := by
  decide +kernel
theorem d93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93 y93 37 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c93

def x94 : List ℕ := x93
def y94 : List ℕ := y91.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c94 : searchAt [(x91, y91, 107), (x92, y92, 71), (x93, y93, 37)] 15 x94 y94 37 = true := by
  decide +kernel
theorem d94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94 y94 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d91 C
    · exact d92 C
    · exact d93 C
    ) _ _ _ _ (by norm_num) c94

def x95 : List ℕ := x93
def y95 : List ℕ := y90.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c95 : searchAt [(x81, y81, 211), (x82, y82, 151), (x83, y83, 105), (x90, y90, 47), (x94, y94, 37)] 16 x95 y95 37 = true := by
  decide +kernel
theorem d95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95 y95 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d81 C
    · exact d82 C
    · exact d83 C
    · exact d90 C
    · exact d94 C
    ) _ _ _ _ (by norm_num) c95

def x96 : List ℕ := x93
def y96 : List ℕ := y71.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c96 : searchAt [(x63, y63, 191), (x64, y64, 127), (x65, y65, 105), (x71, y71, 47), (x80, y80, 43), (x95, y95, 37)] 17 x96 y96 37 = true := by
  decide +kernel
theorem d96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96 y96 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d63 C
    · exact d64 C
    · exact d65 C
    · exact d71 C
    · exact d80 C
    · exact d95 C
    ) _ _ _ _ (by norm_num) c96

def x97 : List ℕ := [127, 71, 47, 43, 29, 23, 11, 5]
def y97 : List ℕ := [463, 383, 367, 347, 283, 281, 257, 191, 173, 137, 53, 31, 19] ++ y6.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c97 : searchAt [] 3 x97 y97 253 = true := by
  decide +kernel
theorem d97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97 y97 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c97

def x98 : List ℕ := x97.tail
def y98 : List ℕ := [127, 53, 31, 19] ++ y6.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c98 : searchAt [] 9 x98 y98 71 = true := by
  decide +kernel
theorem d98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98 y98 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c98

def x99 : List ℕ := 127 :: x98.tail
def y99 : List ℕ := [431, 383, 367, 347, 281, 257, 191, 173, 137, 107, 71] ++ y98.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c99 : searchAt [] 4 x99 y99 253 = true := by
  decide +kernel
theorem d99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99 y99 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c99

def x100 : List ℕ := x98.tail
def y100 : List ℕ := [127, 107, 71] ++ y98.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c100 : searchAt [] 11 x100 y100 93 = true := by
  decide +kernel
theorem d100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100 y100 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c100

def x101 : List ℕ := x100
def y101 : List ℕ := y100.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c101 : searchAt [(x99, y99, 253), (x100, y100, 93)] 16 x101 y101 47 = true := by
  decide +kernel
theorem d101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101 y101 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d99 C
    · exact d100 C
    ) _ _ _ _ (by norm_num) c101

def x102 : List ℕ := 71 :: x97.drop 3
def y102 : List ℕ := [257, 191, 173, 137, 127, 53, 47] ++ y98.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c102 : searchAt [] 3 x102 y102 141 = true := by
  decide +kernel
theorem d102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x102 y102 141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c102

def x103 : List ℕ := x97.drop 3
def y103 : List ℕ := [71, 53, 47] ++ y98.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c103 : searchAt [] 12 x103 y103 43 = true := by
  decide +kernel
theorem d103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103 y103 43 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c103

def x104 : List ℕ := x103
def y104 : List ℕ := y103.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c104 : searchAt [(x102, y102, 141), (x103, y103, 43)] 14 x104 y104 43 = true := by
  decide +kernel
theorem d104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104 y104 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d102 C
    · exact d103 C
    ) _ _ _ _ (by norm_num) c104

def x105 : List ℕ := [281, 191, 173, 127, 47, 29, 23, 11, 5]
def y105 : List ℕ := [263, 137, 131, 107, 71, 53, 43] ++ y98.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c105 : searchAt [] 2 x105 y105 281 = true := by
  decide +kernel
theorem d105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105 y105 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c105

def x106 : List ℕ := x105.tail
def y106 : List ℕ := 281 :: y105
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c106 : searchAt [] 4 x106 y106 191 = true := by
  decide +kernel
theorem d106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106 y106 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c106

def x107 : List ℕ := x106.tail
def y107 : List ℕ := 191 :: y105.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c107 : searchAt [] 6 x107 y107 173 = true := by
  decide +kernel
theorem d107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107 y107 173 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c107

def x108 : List ℕ := x107.tail
def y108 : List ℕ := 173 :: y105.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c108 : searchAt [] 9 x108 y108 127 = true := by
  decide +kernel
theorem d108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108 y108 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c108

def x109 : List ℕ := x108.tail
def y109 : List ℕ := 127 :: y105.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c109 : searchAt [] 9 x109 y109 93 = true := by
  decide +kernel
theorem d109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109 y109 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c109

def x110 : List ℕ := [191, 131, 127, 29, 23, 11, 5]
def y110 : List ℕ := [173, 137, 107, 71, 53, 47] ++ y109.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c110 : searchAt [] 2 x110 y110 191 = true := by
  decide +kernel
theorem d110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x110 y110 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c110

def x111 : List ℕ := x110.tail
def y111 : List ℕ := 191 :: y110
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c111 : searchAt [] 3 x111 y111 131 = true := by
  decide +kernel
theorem d111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111 y111 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c111

def x112 : List ℕ := x111.tail
def y112 : List ℕ := 131 :: y110.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c112 : searchAt [] 8 x112 y112 127 = true := by
  decide +kernel
theorem d112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112 y112 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c112

def x113 : List ℕ := x97.drop 4
def y113 : List ℕ := 127 :: y112.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c113 : searchAt [] 8 x113 y113 113 = true := by
  decide +kernel
theorem d113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113 y113 113 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c113

def x114 : List ℕ := x113
def y114 : List ℕ := y112.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c114 : searchAt [(x110, y110, 191), (x111, y111, 131), (x112, y112, 127), (x113, y113, 113)] 14 x114 y114 29 = true := by
  decide +kernel
theorem d114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114 y114 29 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d110 C
    · exact d111 C
    · exact d112 C
    · exact d113 C
    ) _ _ _ _ (by norm_num) c114

def x115 : List ℕ := x113
def y115 : List ℕ := y114.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c115 : searchAt [(x105, y105, 281), (x106, y106, 191), (x107, y107, 173), (x108, y108, 127), (x109, y109, 93), (x114, y114, 29)] 16 x115 y115 29 = true := by
  decide +kernel
theorem d115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115 y115 29 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d105 C
    · exact d106 C
    · exact d107 C
    · exact d108 C
    · exact d109 C
    · exact d114 C
    ) _ _ _ _ (by norm_num) c115

def x116 : List ℕ := [191, 157, 79, 53, 47, 43, 23, 11, 5]
def y116 : List ℕ := [137, 127, 59, 31, 29] ++ y98.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c116 : searchAt [] 6 x116 y116 191 = true := by
  decide +kernel
theorem d116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116 y116 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c116

def x117 : List ℕ := x116.tail
def y117 : List ℕ := 191 :: y116
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c117 : searchAt [] 9 x117 y117 157 = true := by
  decide +kernel
theorem d117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117 y117 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c117

def x118 : List ℕ := x117.tail
def y118 : List ℕ := 157 :: y116
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c118 : searchAt [] 7 x118 y118 157 = true := by
  decide +kernel
theorem d118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118 y118 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c118

def x119 : List ℕ := x118.tail
def y119 : List ℕ := 79 :: y116.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c119 : searchAt [] 14 x119 y119 53 = true := by
  decide +kernel
theorem d119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119 y119 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c119

def x120 : List ℕ := [157, 137, 127, 79, 71] ++ x119.tail
def y120 : List ℕ := [283, 281, 257, 191, 59, 53] ++ y116.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c120 : searchAt [] 3 x120 y120 157 = true := by
  decide +kernel
theorem d120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120 y120 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c120

def x121 : List ℕ := x120.tail
def y121 : List ℕ := 157 :: y120.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c121 : searchAt [] 5 x121 y121 137 = true := by
  decide +kernel
theorem d121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121 y121 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c121

def x122 : List ℕ := x121.tail
def y122 : List ℕ := 137 :: y121.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c122 : searchAt [] 12 x122 y122 127 = true := by
  decide +kernel
theorem d122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x122 y122 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c122

def x123 : List ℕ := x122.tail
def y123 : List ℕ := 127 :: y121.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c123 : searchAt [] 12 x123 y123 79 = true := by
  decide +kernel
theorem d123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x123 y123 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c123

def x124 : List ℕ := x123.tail
def y124 : List ℕ := 79 :: y121.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c124 : searchAt [] 14 x124 y124 71 = true := by
  decide +kernel
theorem d124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x124 y124 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c124

def x125 : List ℕ := [313, 191, 157, 137, 79] ++ x119.tail
def y125 : List ℕ := [281, 257, 127, 107, 71] ++ y121.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c125 : searchAt [] 2 x125 y125 313 = true := by
  decide +kernel
theorem d125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125 y125 313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c125

def x126 : List ℕ := x125.tail
def y126 : List ℕ := 313 :: y125
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c126 : searchAt [] 3 x126 y126 191 = true := by
  decide +kernel
theorem d126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126 y126 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c126

def x127 : List ℕ := x126.tail
def y127 : List ℕ := 191 :: y125.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c127 : searchAt [] 5 x127 y127 157 = true := by
  decide +kernel
theorem d127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x127 y127 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c127

def x128 : List ℕ := x127.tail
def y128 : List ℕ := 157 :: y127.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c128 : searchAt [] 6 x128 y128 137 = true := by
  decide +kernel
theorem d128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x128 y128 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c128

def x129 : List ℕ := x128.tail
def y129 : List ℕ := 137 :: y127.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c129 : searchAt [] 10 x129 y129 79 = true := by
  decide +kernel
theorem d129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x129 y129 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c129

def x130 : List ℕ := x119.tail
def y130 : List ℕ := [179, 137, 127, 107, 89, 79] ++ y125.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c130 : searchAt [] 2 x130 y130 185 = true := by
  decide +kernel
theorem d130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x130 y130 185 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c130

def x131 : List ℕ := x130
def y131 : List ℕ := 79 :: y125.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c131 : searchAt [(x130, y130, 185)] 17 x131 y131 47 = true := by
  decide +kernel
theorem d131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x131 y131 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d130 C
    ) _ _ _ _ (by norm_num) c131

def x132 : List ℕ := x130
def y132 : List ℕ := y131.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c132 : searchAt [(x125, y125, 313), (x126, y126, 191), (x127, y127, 157), (x128, y128, 137), (x129, y129, 79), (x131, y131, 47)] 13 x132 y132 47 = true := by
  decide +kernel
theorem d132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132 y132 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d125 C
    · exact d126 C
    · exact d127 C
    · exact d128 C
    · exact d129 C
    · exact d131 C
    ) _ _ _ _ (by norm_num) c132

def x133 : List ℕ := x130
def y133 : List ℕ := y121.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c133 : searchAt [(x120, y120, 157), (x121, y121, 137), (x122, y122, 127), (x123, y123, 79), (x124, y124, 71), (x132, y132, 47)] 17 x133 y133 47 = true := by
  decide +kernel
theorem d133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x133 y133 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d120 C
    · exact d121 C
    · exact d122 C
    · exact d123 C
    · exact d124 C
    · exact d132 C
    ) _ _ _ _ (by norm_num) c133

def x134 : List ℕ := [367, 191, 127, 79, 53, 43, 23, 11, 5]
def y134 : List ℕ := [317, 257, 211, 157, 137, 71, 59, 47] ++ y133.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c134 : searchAt [] 2 x134 y134 367 = true := by
  decide +kernel
theorem d134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x134 y134 367 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c134

def x135 : List ℕ := x134.tail
def y135 : List ℕ := 367 :: y134
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c135 : searchAt [] 3 x135 y135 191 = true := by
  decide +kernel
theorem d135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x135 y135 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c135

def x136 : List ℕ := x135.tail
def y136 : List ℕ := 191 :: y134.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c136 : searchAt [] 4 x136 y136 127 = true := by
  decide +kernel
theorem d136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x136 y136 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c136

def x137 : List ℕ := x136.tail
def y137 : List ℕ := 127 :: y136.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c137 : searchAt [] 8 x137 y137 79 = true := by
  decide +kernel
theorem d137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137 y137 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c137

def x138 : List ℕ := x137.tail
def y138 : List ℕ := 79 :: y137.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c138 : searchAt [] 12 x138 y138 53 = true := by
  decide +kernel
theorem d138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x138 y138 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c138

def x139 : List ℕ := [127, 79, 71, 43, 23, 11, 5]
def y139 : List ℕ := [137, 107, 59, 53] ++ y137.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c139 : searchAt [] 9 x139 y139 127 = true := by
  decide +kernel
theorem d139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x139 y139 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c139

def x140 : List ℕ := x139.tail
def y140 : List ℕ := 127 :: y139.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c140 : searchAt [] 9 x140 y140 79 = true := by
  decide +kernel
theorem d140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x140 y140 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c140

def x141 : List ℕ := x140.tail
def y141 : List ℕ := 79 :: y139.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c141 : searchAt [] 14 x141 y141 71 = true := by
  decide +kernel
theorem d141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x141 y141 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c141

def x142 : List ℕ := [137, 127, 89, 43, 23, 11, 5]
def y142 : List ℕ := [257, 191, 107, 79, 71] ++ y141.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c142 : searchAt [] 3 x142 y142 137 = true := by
  decide +kernel
theorem d142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x142 y142 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c142

def x143 : List ℕ := x142.tail
def y143 : List ℕ := 137 :: y142.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c143 : searchAt [] 4 x143 y143 127 = true := by
  decide +kernel
theorem d143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x143 y143 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c143

def x144 : List ℕ := x143.tail
def y144 : List ℕ := 127 :: y143.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c144 : searchAt [] 4 x144 y144 89 = true := by
  decide +kernel
theorem d144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x144 y144 89 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c144

def x145 : List ℕ := x130.tail
def y145 : List ℕ := 89 :: y142.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c145 : searchAt [] 11 x145 y145 85 = true := by
  decide +kernel
theorem d145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x145 y145 85 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c145

def x146 : List ℕ := x145
def y146 : List ℕ := y142.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c146 : searchAt [(x142, y142, 137), (x143, y143, 127), (x144, y144, 89), (x145, y145, 85)] 12 x146 y146 43 = true := by
  decide +kernel
theorem d146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x146 y146 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d142 C
    · exact d143 C
    · exact d144 C
    · exact d145 C
    ) _ _ _ _ (by norm_num) c146

def x147 : List ℕ := x145
def y147 : List ℕ := y139.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c147 : searchAt [(x139, y139, 127), (x140, y140, 79), (x141, y141, 71), (x146, y146, 43)] 14 x147 y147 43 = true := by
  decide +kernel
theorem d147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x147 y147 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d139 C
    · exact d140 C
    · exact d141 C
    · exact d146 C
    ) _ _ _ _ (by norm_num) c147

def x148 : List ℕ := x145
def y148 : List ℕ := y147.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c148 : searchAt [(x134, y134, 367), (x135, y135, 191), (x136, y136, 127), (x137, y137, 79), (x138, y138, 53), (x147, y147, 43)] 16 x148 y148 43 = true := by
  decide +kernel
theorem d148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x148 y148 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d134 C
    · exact d135 C
    · exact d136 C
    · exact d137 C
    · exact d138 C
    · exact d147 C
    ) _ _ _ _ (by norm_num) c148

def x149 : List ℕ := [137, 127, 53, 47, 23, 11, 5]
def y149 : List ℕ := [211, 131, 109, 79, 59, 43] ++ y133.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c149 : searchAt [] 2 x149 y149 273 = true := by
  decide +kernel
theorem d149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x149 y149 273 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c149

def x150 : List ℕ := x149.tail
def y150 : List ℕ := 137 :: y149.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c150 : searchAt [] 7 x150 y150 127 = true := by
  decide +kernel
theorem d150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x150 y150 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c150

def x151 : List ℕ := x150.tail
def y151 : List ℕ := 127 :: y149.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c151 : searchAt [] 6 x151 y151 105 = true := by
  decide +kernel
theorem d151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x151 y151 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c151

def x152 : List ℕ := [191, 131, 127, 79, 71, 47, 23, 11, 5]
def y152 : List ℕ := [367, 283, 157, 137, 59, 53] ++ y151.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c152 : searchAt [] 2 x152 y152 381 = true := by
  decide +kernel
theorem d152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x152 y152 381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c152

def x153 : List ℕ := x152.tail
def y153 : List ℕ := 191 :: y152.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c153 : searchAt [] 3 x153 y153 131 = true := by
  decide +kernel
theorem d153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x153 y153 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c153

def x154 : List ℕ := x153.tail
def y154 : List ℕ := 131 :: y152.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c154 : searchAt [] 11 x154 y154 127 = true := by
  decide +kernel
theorem d154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x154 y154 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c154

def x155 : List ℕ := x154.tail
def y155 : List ℕ := 127 :: y154.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c155 : searchAt [] 12 x155 y155 79 = true := by
  decide +kernel
theorem d155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x155 y155 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c155

def x156 : List ℕ := x155.tail
def y156 : List ℕ := 79 :: y154.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c156 : searchAt [] 15 x156 y156 71 = true := by
  decide +kernel
theorem d156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x156 y156 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c156

def x157 : List ℕ := [367, 191, 157, 127, 79, 47, 23, 11, 5]
def y157 : List ℕ := [313, 281, 263, 197, 137, 131, 107, 71] ++ y154.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c157 : searchAt [] 2 x157 y157 367 = true := by
  decide +kernel
theorem d157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x157 y157 367 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c157

def x158 : List ℕ := x157.tail
def y158 : List ℕ := 367 :: y157
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c158 : searchAt [] 3 x158 y158 191 = true := by
  decide +kernel
theorem d158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x158 y158 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c158

def x159 : List ℕ := x158.tail
def y159 : List ℕ := 191 :: y157.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c159 : searchAt [] 6 x159 y159 157 = true := by
  decide +kernel
theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x159 y159 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c159

def x160 : List ℕ := x159.tail
def y160 : List ℕ := 157 :: y159.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c160 : searchAt [] 8 x160 y160 127 = true := by
  decide +kernel
theorem d160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x160 y160 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c160

def x161 : List ℕ := x160.tail
def y161 : List ℕ := 127 :: y159.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c161 : searchAt [] 11 x161 y161 79 = true := by
  decide +kernel
theorem d161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x161 y161 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c161

def x162 : List ℕ := [137, 127, 47, 23, 11, 5]
def y162 : List ℕ := [269, 263, 239, 197, 191, 179, 131, 109, 107, 89, 79] ++ y159.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c162 : searchAt [] 3 x162 y162 137 = true := by
  decide +kernel
theorem d162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x162 y162 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c162

def x163 : List ℕ := x162.tail
def y163 : List ℕ := [137, 131, 109, 107, 89, 79] ++ y159.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c163 : searchAt [] 8 x163 y163 127 = true := by
  decide +kernel
theorem d163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x163 y163 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c163

def x164 : List ℕ := x151.tail
def y164 : List ℕ := 127 :: y163.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c164 : searchAt [] 11 x164 y164 93 = true := by
  decide +kernel
theorem d164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x164 y164 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c164

def x165 : List ℕ := x164
def y165 : List ℕ := y164.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c165 : searchAt [(x162, y162, 137), (x163, y163, 127), (x164, y164, 93)] 15 x165 y165 47 = true := by
  decide +kernel
theorem d165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x165 y165 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d162 C
    · exact d163 C
    · exact d164 C
    ) _ _ _ _ (by norm_num) c165

def x166 : List ℕ := x164
def y166 : List ℕ := y165.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c166 : searchAt [(x157, y157, 367), (x158, y158, 191), (x159, y159, 157), (x160, y160, 127), (x161, y161, 79), (x165, y165, 47)] 14 x166 y166 47 = true := by
  decide +kernel
theorem d166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x166 y166 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d157 C
    · exact d158 C
    · exact d159 C
    · exact d160 C
    · exact d161 C
    · exact d165 C
    ) _ _ _ _ (by norm_num) c166

def x167 : List ℕ := x164
def y167 : List ℕ := y153.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c167 : searchAt [(x152, y152, 381), (x153, y153, 131), (x154, y154, 127), (x155, y155, 79), (x156, y156, 71), (x166, y166, 47)] 14 x167 y167 47 = true := by
  decide +kernel
theorem d167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x167 y167 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d152 C
    · exact d153 C
    · exact d154 C
    · exact d155 C
    · exact d156 C
    · exact d166 C
    ) _ _ _ _ (by norm_num) c167

def x168 : List ℕ := [59, 23, 11, 5]
def y168 : List ℕ := [53, 47] ++ y167.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c168 : searchAt [] 12 x168 y168 59 = true := by
  decide +kernel
theorem d168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x168 y168 59 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c168

def x169 : List ℕ := [131, 127, 71, 23, 11, 5]
def y169 : List ℕ := [239, 229, 191, 179, 137, 109, 107, 89, 79, 59] ++ y168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c169 : searchAt [] 2 x169 y169 261 = true := by
  decide +kernel
theorem d169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x169 y169 261 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c169

def x170 : List ℕ := x169.tail
def y170 : List ℕ := [131, 109, 107, 89, 79, 59] ++ y168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c170 : searchAt [] 9 x170 y170 127 = true := by
  decide +kernel
theorem d170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x170 y170 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c170

def x171 : List ℕ := x170.tail
def y171 : List ℕ := 127 :: y170.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c171 : searchAt [] 5 x171 y171 71 = true := by
  decide +kernel
theorem d171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x171 y171 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c171

def x172 : List ℕ := [127, 107, 23, 11, 5]
def y172 : List ℕ := [137, 131, 109, 89, 79, 71, 59] ++ y168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c172 : searchAt [] 8 x172 y172 127 = true := by
  decide +kernel
theorem d172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x172 y172 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c172

def x173 : List ℕ := x172.tail
def y173 : List ℕ := 127 :: y172.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c173 : searchAt [] 8 x173 y173 107 = true := by
  decide +kernel
theorem d173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x173 y173 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c173

def x174 : List ℕ := [23, 11, 5]
def y174 : List ℕ := 107 :: y172.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c174 : searchAt [] 13 x174 y174 89 = true := by
  decide +kernel
theorem d174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x174 y174 89 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c174

def x175 : List ℕ := x174
def y175 : List ℕ := y173.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c175 : searchAt [(x172, y172, 127), (x173, y173, 107), (x174, y174, 89)] 12 x175 y175 45 = true := by
  decide +kernel
theorem d175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x175 y175 45 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d172 C
    · exact d173 C
    · exact d174 C
    ) _ _ _ _ (by norm_num) c175

def x176 : List ℕ := x174
def y176 : List ℕ := 59 :: y168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c176 : searchAt [(x169, y169, 261), (x170, y170, 127), (x171, y171, 71), (x175, y175, 45)] 15 x176 y176 45 = true := by
  decide +kernel
theorem d176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x176 y176 45 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d169 C
    · exact d170 C
    · exact d171 C
    · exact d175 C
    ) _ _ _ _ (by norm_num) c176

def x177 : List ℕ := x174
def y177 : List ℕ := y168.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c177 : searchAt [(x168, y168, 59), (x176, y176, 45)] 19 x177 y177 45 = true := by
  decide +kernel
theorem d177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x177 y177 45 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d168 C
    · exact d176 C
    ) _ _ _ _ (by norm_num) c177

def x178 : List ℕ := x174
def y178 : List ℕ := y167.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c178 : searchAt [(x149, y149, 273), (x150, y150, 127), (x151, y151, 105), (x167, y167, 47), (x177, y177, 45)] 16 x178 y178 23 = true := by
  decide +kernel
theorem d178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x178 y178 23 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d149 C
    · exact d150 C
    · exact d151 C
    · exact d167 C
    · exact d177 C
    ) _ _ _ _ (by norm_num) c178

def x179 : List ℕ := x174
def y179 : List ℕ := y116.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c179 : searchAt [(x116, y116, 191), (x117, y117, 157), (x118, y118, 157), (x119, y119, 53), (x133, y133, 47), (x148, y148, 43), (x178, y178, 23)] 19 x179 y179 23 = true := by
  decide +kernel
theorem d179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x179 y179 23 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d116 C
    · exact d117 C
    · exact d118 C
    · exact d119 C
    · exact d133 C
    · exact d148 C
    · exact d178 C
    ) _ _ _ _ (by norm_num) c179

def x180 : List ℕ := [127, 61, 53, 47, 43, 31, 29, 11, 5]
def y180 : List ℕ := [211, 191, 173, 23] ++ y98.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c180 : searchAt [] 11 x180 y180 253 = true := by
  decide +kernel
theorem d180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x180 y180 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c180

def x181 : List ℕ := x180.tail
def y181 : List ℕ := 127 :: y180.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c181 : searchAt [] 13 x181 y181 121 = true := by
  decide +kernel
theorem d181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x181 y181 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c181

def x182 : List ℕ := x181.tail
def y182 : List ℕ := 61 :: y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c182 : searchAt [] 15 x182 y182 53 = true := by
  decide +kernel
theorem d182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x182 y182 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c182

def x183 : List ℕ := [487, 383, 283, 191, 127, 71, 61] ++ x182.tail
def y183 : List ℕ := [751, 463, 347, 281, 257, 173, 53] ++ y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c183 : searchAt [] 3 x183 y183 487 = true := by
  decide +kernel
theorem d183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x183 y183 487 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c183

def x184 : List ℕ := x183.tail
def y184 : List ℕ := 487 :: y183.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c184 : searchAt [] 4 x184 y184 383 = true := by
  decide +kernel
theorem d184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x184 y184 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c184

def x185 : List ℕ := x184.tail
def y185 : List ℕ := 383 :: y183.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c185 : searchAt [] 8 x185 y185 283 = true := by
  decide +kernel
theorem d185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x185 y185 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c185

def x186 : List ℕ := x185.tail
def y186 : List ℕ := 283 :: y183.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c186 : searchAt [] 10 x186 y186 191 = true := by
  decide +kernel
theorem d186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x186 y186 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c186

def x187 : List ℕ := 347 :: x186.tail
def y187 : List ℕ := [383, 283, 281, 257, 191] ++ y185.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c187 : searchAt [] 5 x187 y187 347 = true := by
  decide +kernel
theorem d187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x187 y187 347 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c187

def x188 : List ℕ := x186.tail
def y188 : List ℕ := 347 :: y187.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c188 : searchAt [] 9 x188 y188 253 = true := by
  decide +kernel
theorem d188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x188 y188 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c188

def x189 : List ℕ := x188
def y189 : List ℕ := y187.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c189 : searchAt [(x187, y187, 347), (x188, y188, 253)] 14 x189 y189 127 = true := by
  decide +kernel
theorem d189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x189 y189 127 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d187 C
    · exact d188 C
    ) _ _ _ _ (by norm_num) c189

def x190 : List ℕ := [563, 283] ++ x188.tail
def y190 : List ℕ := [521, 487, 463, 383, 347, 281, 257, 191, 173, 127] ++ y186.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c190 : searchAt [] 2 x190 y190 563 = true := by
  decide +kernel
theorem d190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x190 y190 563 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c190

def x191 : List ℕ := x190.tail
def y191 : List ℕ := 563 :: y190
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c191 : searchAt [] 3 x191 y191 283 = true := by
  decide +kernel
theorem d191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x191 y191 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c191

def x192 : List ℕ := x188.tail
def y192 : List ℕ := [283, 281, 257, 191, 173, 127] ++ y186.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c192 : searchAt [] 8 x192 y192 281 = true := by
  decide +kernel
theorem d192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x192 y192 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c192

def x193 : List ℕ := x192
def y193 : List ℕ := 127 :: y186.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c193 : searchAt [(x190, y190, 563), (x191, y191, 283), (x192, y192, 281)] 15 x193 y193 71 = true := by
  decide +kernel
theorem d193 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x193 y193 71 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d190 C
    · exact d191 C
    · exact d192 C
    ) _ _ _ _ (by norm_num) c193

def x194 : List ℕ := [257, 191, 127] ++ x192.tail
def y194 : List ℕ := [487, 463, 383, 347, 281, 173, 107, 71] ++ y193.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c194 : searchAt [] 2 x194 y194 513 = true := by
  decide +kernel
theorem d194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x194 y194 513 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c194

def x195 : List ℕ := x194.tail
def y195 : List ℕ := [257, 173, 107, 71] ++ y193.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c195 : searchAt [] 9 x195 y195 191 = true := by
  decide +kernel
theorem d195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x195 y195 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c195

def x196 : List ℕ := x195.tail
def y196 : List ℕ := 191 :: y195.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c196 : searchAt [] 12 x196 y196 127 = true := by
  decide +kernel
theorem d196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x196 y196 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c196

def x197 : List ℕ := x192.tail
def y197 : List ℕ := 127 :: y195.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c197 : searchAt [] 12 x197 y197 121 = true := by
  decide +kernel
theorem d197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x197 y197 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c197

def x198 : List ℕ := x197
def y198 : List ℕ := y195.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c198 : searchAt [(x194, y194, 513), (x195, y195, 191), (x196, y196, 127), (x197, y197, 121)] 14 x198 y198 61 = true := by
  decide +kernel
theorem d198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x198 y198 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d194 C
    · exact d195 C
    · exact d196 C
    · exact d197 C
    ) _ _ _ _ (by norm_num) c198

def x199 : List ℕ := [173, 71] ++ x182.tail
def y199 : List ℕ := [281, 257, 191, 127, 61] ++ y193.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c199 : searchAt [] 4 x199 y199 173 = true := by
  decide +kernel
theorem d199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x199 y199 173 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c199

def x200 : List ℕ := x199.tail
def y200 : List ℕ := 173 :: y199.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c200 : searchAt [] 8 x200 y200 141 = true := by
  decide +kernel
theorem d200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x200 y200 141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c200

def x201 : List ℕ := x182.tail
def y201 : List ℕ := 71 :: y199.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c201 : searchAt [] 15 x201 y201 47 = true := by
  decide +kernel
theorem d201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x201 y201 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c201

def x202 : List ℕ := x201
def y202 : List ℕ := y201.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c202 : searchAt [(x199, y199, 173), (x200, y200, 141), (x201, y201, 47)] 17 x202 y202 47 = true := by
  decide +kernel
theorem d202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x202 y202 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d199 C
    · exact d200 C
    · exact d201 C
    ) _ _ _ _ (by norm_num) c202

def x203 : List ℕ := x201
def y203 : List ℕ := y193.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c203 : searchAt [(x183, y183, 487), (x184, y184, 383), (x185, y185, 283), (x186, y186, 191), (x189, y189, 127), (x193, y193, 71), (x198, y198, 61), (x202, y202, 47)] 16 x203 y203 47 = true := by
  decide +kernel
theorem d203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x203 y203 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d183 C
    · exact d184 C
    · exact d185 C
    · exact d186 C
    · exact d189 C
    · exact d193 C
    · exact d198 C
    · exact d202 C
    ) _ _ _ _ (by norm_num) c203

def x204 : List ℕ := [463, 127, 61, 53] ++ x201.tail
def y204 : List ℕ := [383, 347, 317, 257, 211, 191, 173, 71, 47] ++ y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c204 : searchAt [] 2 x204 y204 463 = true := by
  decide +kernel
theorem d204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x204 y204 463 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c204

def x205 : List ℕ := x204.tail
def y205 : List ℕ := 463 :: y204
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c205 : searchAt [] 4 x205 y205 253 = true := by
  decide +kernel
theorem d205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x205 y205 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c205

def x206 : List ℕ := x205.tail
def y206 : List ℕ := [127, 71, 47] ++ y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c206 : searchAt [] 9 x206 y206 121 = true := by
  decide +kernel
theorem d206 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x206 y206 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c206

def x207 : List ℕ := x206.tail
def y207 : List ℕ := 61 :: y206.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c207 : searchAt [] 12 x207 y207 53 = true := by
  decide +kernel
theorem d207 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x207 y207 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c207

def x208 : List ℕ := [71, 61] ++ x201.tail
def y208 : List ℕ := [257, 191, 173, 127, 107, 53] ++ y207.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c208 : searchAt [] 2 x208 y208 281 = true := by
  decide +kernel
theorem d208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x208 y208 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c208

def x209 : List ℕ := x208.tail
def y209 : List ℕ := [71, 53] ++ y207.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c209 : searchAt [] 10 x209 y209 61 = true := by
  decide +kernel
theorem d209 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x209 y209 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c209

def x210 : List ℕ := x201.tail
def y210 : List ℕ := 61 :: y209.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c210 : searchAt [] 12 x210 y210 43 = true := by
  decide +kernel
theorem d210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x210 y210 43 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c210

def x211 : List ℕ := x210
def y211 : List ℕ := y209.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c211 : searchAt [(x208, y208, 281), (x209, y209, 61), (x210, y210, 43)] 17 x211 y211 43 = true := by
  decide +kernel
theorem d211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x211 y211 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d208 C
    · exact d209 C
    · exact d210 C
    ) _ _ _ _ (by norm_num) c211

def x212 : List ℕ := x210
def y212 : List ℕ := y207.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c212 : searchAt [(x204, y204, 463), (x205, y205, 253), (x206, y206, 121), (x207, y207, 53), (x211, y211, 43)] 17 x212 y212 43 = true := by
  decide +kernel
theorem d212 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x212 y212 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d204 C
    · exact d205 C
    · exact d206 C
    · exact d207 C
    · exact d211 C
    ) _ _ _ _ (by norm_num) c212

def x213 : List ℕ := [283, 191, 131, 127, 71, 61, 47, 31, 29, 11, 5]
def y213 : List ℕ := [463, 173, 53, 43] ++ y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c213 : searchAt [] 5 x213 y213 283 = true := by
  decide +kernel
theorem d213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x213 y213 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c213

def x214 : List ℕ := x213.tail
def y214 : List ℕ := 283 :: y213.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c214 : searchAt [] 3 x214 y214 191 = true := by
  decide +kernel
theorem d214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x214 y214 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c214

def x215 : List ℕ := x214.tail
def y215 : List ℕ := 191 :: y213.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c215 : searchAt [] 3 x215 y215 131 = true := by
  decide +kernel
theorem d215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x215 y215 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c215

def x216 : List ℕ := x215.tail
def y216 : List ℕ := 131 :: y213.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c216 : searchAt [] 14 x216 y216 127 = true := by
  decide +kernel
theorem d216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x216 y216 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c216

def x217 : List ℕ := x216.tail
def y217 : List ℕ := 127 :: y216.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c217 : searchAt [] 11 x217 y217 71 = true := by
  decide +kernel
theorem d217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x217 y217 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c217

def x218 : List ℕ := [197, 191, 173] ++ x217.tail
def y218 : List ℕ := [131, 127, 107, 71] ++ y216.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c218 : searchAt [] 2 x218 y218 197 = true := by
  decide +kernel
theorem d218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x218 y218 197 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c218

def x219 : List ℕ := x218.tail
def y219 : List ℕ := 197 :: y218
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c219 : searchAt [] 5 x219 y219 191 = true := by
  decide +kernel
theorem d219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x219 y219 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c219

def x220 : List ℕ := x219.tail
def y220 : List ℕ := 191 :: y218
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c220 : searchAt [] 6 x220 y220 173 = true := by
  decide +kernel
theorem d220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x220 y220 173 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c220

def x221 : List ℕ := x217.tail
def y221 : List ℕ := 173 :: y218
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c221 : searchAt [] 8 x221 y221 121 = true := by
  decide +kernel
theorem d221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x221 y221 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c221

def x222 : List ℕ := x221
def y222 : List ℕ := y218.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c222 : searchAt [(x218, y218, 197), (x219, y219, 191), (x220, y220, 173), (x221, y221, 121)] 13 x222 y222 61 = true := by
  decide +kernel
theorem d222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x222 y222 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d218 C
    · exact d219 C
    · exact d220 C
    · exact d221 C
    ) _ _ _ _ (by norm_num) c222

def x223 : List ℕ := [173, 127] ++ x221.tail
def y223 : List ℕ := [263, 197, 191, 131, 107, 71, 61] ++ y216.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c223 : searchAt [] 4 x223 y223 173 = true := by
  decide +kernel
theorem d223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x223 y223 173 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c223

def x224 : List ℕ := x223.tail
def y224 : List ℕ := 173 :: y223.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c224 : searchAt [] 8 x224 y224 127 = true := by
  decide +kernel
theorem d224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x224 y224 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c224

def x225 : List ℕ := x221.tail
def y225 : List ℕ := 127 :: y223.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c225 : searchAt [] 6 x225 y225 93 = true := by
  decide +kernel
theorem d225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x225 y225 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c225

def x226 : List ℕ := x225
def y226 : List ℕ := y224.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c226 : searchAt [(x223, y223, 173), (x224, y224, 127), (x225, y225, 93)] 13 x226 y226 47 = true := by
  decide +kernel
theorem d226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x226 y226 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d223 C
    · exact d224 C
    · exact d225 C
    ) _ _ _ _ (by norm_num) c226

def x227 : List ℕ := 53 :: x210.tail
def y227 : List ℕ := [127, 71, 61, 47] ++ y213.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c227 : searchAt [] 7 x227 y227 105 = true := by
  decide +kernel
theorem d227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x227 y227 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c227

def x228 : List ℕ := [131, 127, 61, 31, 29, 11, 5]
def y228 : List ℕ := [173, 107, 71, 53] ++ y227.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c228 : searchAt [] 5 x228 y228 131 = true := by
  decide +kernel
theorem d228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x228 y228 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c228

def x229 : List ℕ := x228.tail
def y229 : List ℕ := 131 :: y228.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c229 : searchAt [] 8 x229 y229 127 = true := by
  decide +kernel
theorem d229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x229 y229 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c229

def x230 : List ℕ := x229.tail
def y230 : List ℕ := 127 :: y228.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c230 : searchAt [] 7 x230 y230 121 = true := by
  decide +kernel
theorem d230 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x230 y230 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c230

def x231 : List ℕ := x210.tail
def y231 : List ℕ := 61 :: y228.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c231 : searchAt [] 12 x231 y231 61 = true := by
  decide +kernel
theorem d231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x231 y231 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c231

def x232 : List ℕ := x231
def y232 : List ℕ := y231.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c232 : searchAt [(x228, y228, 131), (x229, y229, 127), (x230, y230, 121), (x231, y231, 61)] 15 x232 y232 31 = true := by
  decide +kernel
theorem d232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x232 y232 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d228 C
    · exact d229 C
    · exact d230 C
    · exact d231 C
    ) _ _ _ _ (by norm_num) c232

def x233 : List ℕ := x231
def y233 : List ℕ := y232.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c233 : searchAt [(x227, y227, 105), (x232, y232, 31)] 15 x233 y233 31 = true := by
  decide +kernel
theorem d233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x233 y233 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d227 C
    · exact d232 C
    ) _ _ _ _ (by norm_num) c233

def x234 : List ℕ := x231
def y234 : List ℕ := y233.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c234 : searchAt [(x213, y213, 283), (x214, y214, 191), (x215, y215, 131), (x216, y216, 127), (x217, y217, 71), (x222, y222, 61), (x226, y226, 47), (x233, y233, 31)] 16 x234 y234 31 = true := by
  decide +kernel
theorem d234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x234 y234 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d213 C
    · exact d214 C
    · exact d215 C
    · exact d216 C
    · exact d217 C
    · exact d222 C
    · exact d226 C
    · exact d233 C
    ) _ _ _ _ (by norm_num) c234

def x235 : List ℕ := [191, 127, 53, 47, 29, 11, 5]
def y235 : List ℕ := [173, 131, 43, 31] ++ y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c235 : searchAt [] 2 x235 y235 191 = true := by
  decide +kernel
theorem d235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x235 y235 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c235

def x236 : List ℕ := x235.tail
def y236 : List ℕ := 191 :: y235
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c236 : searchAt [] 4 x236 y236 127 = true := by
  decide +kernel
theorem d236 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x236 y236 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c236

def x237 : List ℕ := x236.tail
def y237 : List ℕ := 127 :: y235.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c237 : searchAt [] 6 x237 y237 105 = true := by
  decide +kernel
theorem d237 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x237 y237 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c237

def x238 : List ℕ := x237.tail
def y238 : List ℕ := 53 :: y237.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c238 : searchAt [] 11 x238 y238 47 = true := by
  decide +kernel
theorem d238 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x238 y238 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c238

def x239 : List ℕ := [29, 11, 5]
def y239 : List ℕ := 47 :: y237.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c239 : searchAt [] 9 x239 y239 29 = true := by
  decide +kernel
theorem d239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x239 y239 29 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c239

def x240 : List ℕ := x239
def y240 : List ℕ := y235.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c240 : searchAt [(x235, y235, 191), (x236, y236, 127), (x237, y237, 105), (x238, y238, 47), (x239, y239, 29)] 12 x240 y240 29 = true := by
  decide +kernel
theorem d240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x240 y240 29 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d235 C
    · exact d236 C
    · exact d237 C
    · exact d238 C
    · exact d239 C
    ) _ _ _ _ (by norm_num) c240

def x241 : List ℕ := [421, 283, 211, 157, 127, 79, 71, 61, 53, 47, 43, 31, 11, 5]
def y241 : List ℕ := [313, 59, 29] ++ y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c241 : searchAt [] 5 x241 y241 421 = true := by
  decide +kernel
theorem d241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x241 y241 421 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c241

def x242 : List ℕ := x241.tail
def y242 : List ℕ := 421 :: y241
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c242 : searchAt [] 4 x242 y242 283 = true := by
  decide +kernel
theorem d242 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x242 y242 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c242

def x243 : List ℕ := x242.tail
def y243 : List ℕ := 283 :: y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c243 : searchAt [] 7 x243 y243 211 = true := by
  decide +kernel
theorem d243 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x243 y243 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c243

def x244 : List ℕ := x243.tail
def y244 : List ℕ := 211 :: y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c244 : searchAt [] 7 x244 y244 157 = true := by
  decide +kernel
theorem d244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x244 y244 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c244

def x245 : List ℕ := x244.tail
def y245 : List ℕ := 157 :: y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c245 : searchAt [] 7 x245 y245 127 = true := by
  decide +kernel
theorem d245 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x245 y245 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c245

def x246 : List ℕ := x245.tail
def y246 : List ℕ := 127 :: y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c246 : searchAt [] 10 x246 y246 79 = true := by
  decide +kernel
theorem d246 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x246 y246 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c246

def x247 : List ℕ := x246.tail
def y247 : List ℕ := 79 :: y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c247 : searchAt [] 8 x247 y247 71 = true := by
  decide +kernel
theorem d247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x247 y247 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c247

def x248 : List ℕ := [281, 257, 211, 157, 127, 79] ++ x247.tail
def y248 : List ℕ := [421, 313, 191, 71] ++ y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c248 : searchAt [] 4 x248 y248 281 = true := by
  decide +kernel
theorem d248 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x248 y248 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c248

def x249 : List ℕ := x248.tail
def y249 : List ℕ := 281 :: y248.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c249 : searchAt [] 8 x249 y249 257 = true := by
  decide +kernel
theorem d249 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x249 y249 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c249

def x250 : List ℕ := x249.tail
def y250 : List ℕ := 257 :: y249.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c250 : searchAt [] 9 x250 y250 211 = true := by
  decide +kernel
theorem d250 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x250 y250 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c250

def x251 : List ℕ := x250.tail
def y251 : List ℕ := 211 :: y249.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c251 : searchAt [] 10 x251 y251 157 = true := by
  decide +kernel
theorem d251 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x251 y251 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c251

def x252 : List ℕ := x251.tail
def y252 : List ℕ := 157 :: y248.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c252 : searchAt [] 11 x252 y252 127 = true := by
  decide +kernel
theorem d252 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x252 y252 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c252

def x253 : List ℕ := x252.tail
def y253 : List ℕ := 127 :: y252.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c253 : searchAt [] 11 x253 y253 79 = true := by
  decide +kernel
theorem d253 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x253 y253 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c253

def x254 : List ℕ := x247.tail
def y254 : List ℕ := 79 :: y252.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c254 : searchAt [] 14 x254 y254 61 = true := by
  decide +kernel
theorem d254 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x254 y254 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c254

def x255 : List ℕ := x254
def y255 : List ℕ := y252.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c255 : searchAt [(x248, y248, 281), (x249, y249, 257), (x250, y250, 211), (x251, y251, 157), (x252, y252, 127), (x253, y253, 79), (x254, y254, 61)] 15 x255 y255 61 = true := by
  decide +kernel
theorem d255 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x255 y255 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d248 C
    · exact d249 C
    · exact d250 C
    · exact d251 C
    · exact d252 C
    · exact d253 C
    · exact d254 C
    ) _ _ _ _ (by norm_num) c255

def x256 : List ℕ := [281, 211, 191, 127, 79] ++ x254.tail
def y256 : List ℕ := [257, 157, 71, 61] ++ y241.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c256 : searchAt [] 2 x256 y256 281 = true := by
  decide +kernel
theorem d256 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x256 y256 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c256

def x257 : List ℕ := x256.tail
def y257 : List ℕ := 281 :: y256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c257 : searchAt [] 4 x257 y257 211 = true := by
  decide +kernel
theorem d257 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x257 y257 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c257

def x258 : List ℕ := x257.tail
def y258 : List ℕ := 211 :: y256.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c258 : searchAt [] 6 x258 y258 191 = true := by
  decide +kernel
theorem d258 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x258 y258 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c258

def x259 : List ℕ := x258.tail
def y259 : List ℕ := 191 :: y256.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c259 : searchAt [] 7 x259 y259 127 = true := by
  decide +kernel
theorem d259 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x259 y259 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c259

def x260 : List ℕ := x259.tail
def y260 : List ℕ := 127 :: y256.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c260 : searchAt [] 11 x260 y260 79 = true := by
  decide +kernel
theorem d260 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x260 y260 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c260

def x261 : List ℕ := x254.tail
def y261 : List ℕ := 79 :: y260.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c261 : searchAt [] 14 x261 y261 53 = true := by
  decide +kernel
theorem d261 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x261 y261 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c261

def x262 : List ℕ := x261
def y262 : List ℕ := y256.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c262 : searchAt [(x256, y256, 281), (x257, y257, 211), (x258, y258, 191), (x259, y259, 127), (x260, y260, 79), (x261, y261, 53)] 13 x262 y262 53 = true := by
  decide +kernel
theorem d262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x262 y262 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d256 C
    · exact d257 C
    · exact d258 C
    · exact d259 C
    · exact d260 C
    · exact d261 C
    ) _ _ _ _ (by norm_num) c262

def x263 : List ℕ := [257, 191, 127, 61, 59] ++ x261.tail
def y263 : List ℕ := [353, 281, 107, 71, 53] ++ y241.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c263 : searchAt [] 5 x263 y263 257 = true := by
  decide +kernel
theorem d263 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x263 y263 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c263

def x264 : List ℕ := x263.tail
def y264 : List ℕ := 257 :: y263.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c264 : searchAt [] 5 x264 y264 191 = true := by
  decide +kernel
theorem d264 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x264 y264 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c264

def x265 : List ℕ := x264.tail
def y265 : List ℕ := 191 :: y264.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c265 : searchAt [] 10 x265 y265 127 = true := by
  decide +kernel
theorem d265 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x265 y265 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c265

def x266 : List ℕ := x265.tail
def y266 : List ℕ := 127 :: y264.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c266 : searchAt [] 7 x266 y266 121 = true := by
  decide +kernel
theorem d266 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x266 y266 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c266

def x267 : List ℕ := x266.tail
def y267 : List ℕ := 61 :: y263.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c267 : searchAt [] 11 x267 y267 59 = true := by
  decide +kernel
theorem d267 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x267 y267 59 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c267

def x268 : List ℕ := [383, 313, 281, 191, 157, 127, 79, 71, 61] ++ x261.tail
def y268 : List ℕ := [283, 257, 107, 59] ++ y267.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c268 : searchAt [] 2 x268 y268 383 = true := by
  decide +kernel
theorem d268 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x268 y268 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c268

def x269 : List ℕ := x268.tail
def y269 : List ℕ := 383 :: y268
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c269 : searchAt [] 4 x269 y269 313 = true := by
  decide +kernel
theorem d269 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x269 y269 313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c269

def x270 : List ℕ := x269.tail
def y270 : List ℕ := 313 :: y268
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c270 : searchAt [] 5 x270 y270 281 = true := by
  decide +kernel
theorem d270 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x270 y270 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c270

def x271 : List ℕ := x270.tail
def y271 : List ℕ := 281 :: y268.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c271 : searchAt [] 10 x271 y271 191 = true := by
  decide +kernel
theorem d271 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x271 y271 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c271

def x272 : List ℕ := 383 :: x271.tail
def y272 : List ℕ := [313, 283, 281, 257, 191] ++ y268.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c272 : searchAt [] 2 x272 y272 383 = true := by
  decide +kernel
theorem d272 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x272 y272 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c272

def x273 : List ℕ := x271.tail
def y273 : List ℕ := 383 :: y272
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c273 : searchAt [] 6 x273 y273 313 = true := by
  decide +kernel
theorem d273 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x273 y273 313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c273

def x274 : List ℕ := x273
def y274 : List ℕ := y272.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c274 : searchAt [(x272, y272, 383), (x273, y273, 313)] 12 x274 y274 157 = true := by
  decide +kernel
theorem d274 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x274 y274 157 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d272 C
    · exact d273 C
    ) _ _ _ _ (by norm_num) c274

def x275 : List ℕ := x273.tail
def y275 : List ℕ := 157 :: y274.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c275 : searchAt [] 12 x275 y275 127 = true := by
  decide +kernel
theorem d275 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x275 y275 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c275

def x276 : List ℕ := x275.tail
def y276 : List ℕ := 127 :: y274.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c276 : searchAt [] 13 x276 y276 79 = true := by
  decide +kernel
theorem d276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x276 y276 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c276

def x277 : List ℕ := x276.tail
def y277 : List ℕ := 79 :: y268.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c277 : searchAt [] 14 x277 y277 71 = true := by
  decide +kernel
theorem d277 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x277 y277 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c277

def x278 : List ℕ := [383, 257, 157, 127, 79] ++ x277.tail
def y278 : List ℕ := [313, 281, 191, 107, 71] ++ y277.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c278 : searchAt [] 2 x278 y278 383 = true := by
  decide +kernel
theorem d278 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x278 y278 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c278

def x279 : List ℕ := x278.tail
def y279 : List ℕ := 383 :: y278
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c279 : searchAt [] 5 x279 y279 257 = true := by
  decide +kernel
theorem d279 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x279 y279 257 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c279

def x280 : List ℕ := x279.tail
def y280 : List ℕ := 257 :: y278.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c280 : searchAt [] 4 x280 y280 157 = true := by
  decide +kernel
theorem d280 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x280 y280 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c280

def x281 : List ℕ := x280.tail
def y281 : List ℕ := 157 :: y278.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c281 : searchAt [] 10 x281 y281 127 = true := by
  decide +kernel
theorem d281 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x281 y281 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c281

def x282 : List ℕ := x281.tail
def y282 : List ℕ := 127 :: y281.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c282 : searchAt [] 9 x282 y282 79 = true := by
  decide +kernel
theorem d282 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x282 y282 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c282

def x283 : List ℕ := x277.tail
def y283 : List ℕ := 79 :: y278.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c283 : searchAt [] 14 x283 y283 61 = true := by
  decide +kernel
theorem d283 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x283 y283 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c283

def x284 : List ℕ := x283
def y284 : List ℕ := y283.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c284 : searchAt [(x278, y278, 383), (x279, y279, 257), (x280, y280, 157), (x281, y281, 127), (x282, y282, 79), (x283, y283, 61)] 15 x284 y284 61 = true := by
  decide +kernel
theorem d284 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x284 y284 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d278 C
    · exact d279 C
    · exact d280 C
    · exact d281 C
    · exact d282 C
    · exact d283 C
    ) _ _ _ _ (by norm_num) c284

def x285 : List ℕ := [127, 107, 71] ++ x261.tail
def y285 : List ℕ := [89, 79, 61] ++ y277.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c285 : searchAt [] 2 x285 y285 253 = true := by
  decide +kernel
theorem d285 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x285 y285 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c285

def x286 : List ℕ := x285.tail
def y286 : List ℕ := 127 :: y285
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c286 : searchAt [] 3 x286 y286 107 = true := by
  decide +kernel
theorem d286 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x286 y286 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c286

def x287 : List ℕ := x286.tail
def y287 : List ℕ := 107 :: y285
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c287 : searchAt [] 11 x287 y287 71 = true := by
  decide +kernel
theorem d287 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x287 y287 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c287

def x288 : List ℕ := [127, 89] ++ x261.tail
def y288 : List ℕ := [191, 107, 79, 71] ++ y285.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c288 : searchAt [] 2 x288 y288 253 = true := by
  decide +kernel
theorem d288 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x288 y288 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c288

def x289 : List ℕ := x288.tail
def y289 : List ℕ := 127 :: y288.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c289 : searchAt [] 3 x289 y289 89 = true := by
  decide +kernel
theorem d289 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x289 y289 89 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c289

def x290 : List ℕ := x261.tail
def y290 : List ℕ := 89 :: y288.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c290 : searchAt [] 13 x290 y290 47 = true := by
  decide +kernel
theorem d290 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x290 y290 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c290

def x291 : List ℕ := x290
def y291 : List ℕ := y288.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c291 : searchAt [(x288, y288, 253), (x289, y289, 89), (x290, y290, 47)] 12 x291 y291 47 = true := by
  decide +kernel
theorem d291 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x291 y291 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d288 C
    · exact d289 C
    · exact d290 C
    ) _ _ _ _ (by norm_num) c291

def x292 : List ℕ := x290
def y292 : List ℕ := y291.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c292 : searchAt [(x285, y285, 253), (x286, y286, 107), (x287, y287, 71), (x291, y291, 47)] 16 x292 y292 47 = true := by
  decide +kernel
theorem d292 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x292 y292 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d285 C
    · exact d286 C
    · exact d287 C
    · exact d291 C
    ) _ _ _ _ (by norm_num) c292

def x293 : List ℕ := x290
def y293 : List ℕ := y277.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c293 : searchAt [(x268, y268, 383), (x269, y269, 313), (x270, y270, 281), (x271, y271, 191), (x274, y274, 157), (x275, y275, 127), (x276, y276, 79), (x277, y277, 71), (x284, y284, 61), (x292, y292, 47)] 17 x293 y293 47 = true := by
  decide +kernel
theorem d293 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x293 y293 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d268 C
    · exact d269 C
    · exact d270 C
    · exact d271 C
    · exact d274 C
    · exact d275 C
    · exact d276 C
    · exact d277 C
    · exact d284 C
    · exact d292 C
    ) _ _ _ _ (by norm_num) c293

def x294 : List ℕ := x290
def y294 : List ℕ := y267.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c294 : searchAt [(x263, y263, 257), (x264, y264, 191), (x265, y265, 127), (x266, y266, 121), (x267, y267, 59), (x293, y293, 47)] 16 x294 y294 47 = true := by
  decide +kernel
theorem d294 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x294 y294 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d263 C
    · exact d264 C
    · exact d265 C
    · exact d266 C
    · exact d267 C
    · exact d293 C
    ) _ _ _ _ (by norm_num) c294

def x295 : List ℕ := [313, 283, 211, 157, 127, 79, 71, 61, 53, 43, 31, 11, 5]
def y295 : List ℕ := [257, 191, 59, 47] ++ y294.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c295 : searchAt [] 2 x295 y295 313 = true := by
  decide +kernel
theorem d295 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x295 y295 313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c295

def x296 : List ℕ := x295.tail
def y296 : List ℕ := 313 :: y295
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c296 : searchAt [] 6 x296 y296 283 = true := by
  decide +kernel
theorem d296 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x296 y296 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c296

def x297 : List ℕ := x296.tail
def y297 : List ℕ := 283 :: y295
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c297 : searchAt [] 5 x297 y297 211 = true := by
  decide +kernel
theorem d297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x297 y297 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c297

def x298 : List ℕ := x297.tail
def y298 : List ℕ := 211 :: y295.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c298 : searchAt [] 5 x298 y298 157 = true := by
  decide +kernel
theorem d298 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x298 y298 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c298

def x299 : List ℕ := x298.tail
def y299 : List ℕ := 157 :: y295.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c299 : searchAt [] 8 x299 y299 127 = true := by
  decide +kernel
theorem d299 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x299 y299 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c299

def x300 : List ℕ := x299.tail
def y300 : List ℕ := 127 :: y299.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c300 : searchAt [] 11 x300 y300 79 = true := by
  decide +kernel
theorem d300 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x300 y300 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c300

def x301 : List ℕ := x300.tail
def y301 : List ℕ := 79 :: y299.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c301 : searchAt [] 10 x301 y301 71 = true := by
  decide +kernel
theorem d301 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x301 y301 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c301

def x302 : List ℕ := 79 :: x301.tail
def y302 : List ℕ := [257, 211, 191, 157, 127, 107, 71] ++ y299.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c302 : searchAt [] 2 x302 y302 313 = true := by
  decide +kernel
theorem d302 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x302 y302 313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c302

def x303 : List ℕ := x301.tail
def y303 : List ℕ := [79, 71] ++ y299.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c303 : searchAt [] 14 x303 y303 61 = true := by
  decide +kernel
theorem d303 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x303 y303 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c303

def x304 : List ℕ := x303
def y304 : List ℕ := y303.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c304 : searchAt [(x302, y302, 313), (x303, y303, 61)] 13 x304 y304 61 = true := by
  decide +kernel
theorem d304 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x304 y304 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d302 C
    · exact d303 C
    ) _ _ _ _ (by norm_num) c304

def x305 : List ℕ := [157, 127, 79] ++ x303.tail
def y305 : List ℕ := [191, 107, 71, 61] ++ y299.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c305 : searchAt [] 5 x305 y305 157 = true := by
  decide +kernel
theorem d305 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x305 y305 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c305

def x306 : List ℕ := x305.tail
def y306 : List ℕ := 157 :: y305.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c306 : searchAt [] 7 x306 y306 127 = true := by
  decide +kernel
theorem d306 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x306 y306 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c306

def x307 : List ℕ := x306.tail
def y307 : List ℕ := 127 :: y305.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c307 : searchAt [] 3 x307 y307 79 = true := by
  decide +kernel
theorem d307 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x307 y307 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c307

def x308 : List ℕ := x303.tail
def y308 : List ℕ := 79 :: y305.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c308 : searchAt [] 11 x308 y308 53 = true := by
  decide +kernel
theorem d308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x308 y308 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c308

def x309 : List ℕ := x308
def y309 : List ℕ := y305.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c309 : searchAt [(x305, y305, 157), (x306, y306, 127), (x307, y307, 79), (x308, y308, 53)] 13 x309 y309 53 = true := by
  decide +kernel
theorem d309 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x309 y309 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d305 C
    · exact d306 C
    · exact d307 C
    · exact d308 C
    ) _ _ _ _ (by norm_num) c309

def x310 : List ℕ := [283, 157, 127, 107, 79, 71, 61, 43, 31, 11, 5]
def y310 : List ℕ := [257, 191, 59, 53] ++ y295.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c310 : searchAt [] 2 x310 y310 283 = true := by
  decide +kernel
theorem d310 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x310 y310 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c310

def x311 : List ℕ := x310.tail
def y311 : List ℕ := 283 :: y310
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c311 : searchAt [] 3 x311 y311 157 = true := by
  decide +kernel
theorem d311 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x311 y311 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c311

def x312 : List ℕ := x311.tail
def y312 : List ℕ := 157 :: y310.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c312 : searchAt [] 5 x312 y312 127 = true := by
  decide +kernel
theorem d312 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x312 y312 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c312

def x313 : List ℕ := x312.tail
def y313 : List ℕ := 127 :: y312.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c313 : searchAt [] 7 x313 y313 107 = true := by
  decide +kernel
theorem d313 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x313 y313 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c313

def x314 : List ℕ := x313.tail
def y314 : List ℕ := 107 :: y312.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c314 : searchAt [] 10 x314 y314 79 = true := by
  decide +kernel
theorem d314 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x314 y314 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c314

def x315 : List ℕ := x314.tail
def y315 : List ℕ := 79 :: y312.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c315 : searchAt [] 13 x315 y315 71 = true := by
  decide +kernel
theorem d315 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x315 y315 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c315

def x316 : List ℕ := [191, 127] ++ x315.tail
def y316 : List ℕ := [269, 257, 239, 179, 107, 89, 79, 71] ++ y312.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c316 : searchAt [] 4 x316 y316 191 = true := by
  decide +kernel
theorem d316 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x316 y316 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c316

def x317 : List ℕ := x316.tail
def y317 : List ℕ := 191 :: y316.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c317 : searchAt [] 4 x317 y317 127 = true := by
  decide +kernel
theorem d317 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x317 y317 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c317

def x318 : List ℕ := x315.tail
def y318 : List ℕ := 127 :: y316.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c318 : searchAt [] 6 x318 y318 121 = true := by
  decide +kernel
theorem d318 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x318 y318 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c318

def x319 : List ℕ := x318
def y319 : List ℕ := y318.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c319 : searchAt [(x316, y316, 191), (x317, y317, 127), (x318, y318, 121)] 12 x319 y319 61 = true := by
  decide +kernel
theorem d319 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x319 y319 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d316 C
    · exact d317 C
    · exact d318 C
    ) _ _ _ _ (by norm_num) c319

def x320 : List ℕ := [157, 127, 107, 79, 43, 31, 11, 5]
def y320 : List ℕ := [191, 71, 61] ++ y312.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c320 : searchAt [] 4 x320 y320 157 = true := by
  decide +kernel
theorem d320 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x320 y320 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c320

def x321 : List ℕ := x320.tail
def y321 : List ℕ := 157 :: y320.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c321 : searchAt [] 4 x321 y321 127 = true := by
  decide +kernel
theorem d321 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x321 y321 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c321

def x322 : List ℕ := x321.tail
def y322 : List ℕ := 127 :: y320.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c322 : searchAt [] 5 x322 y322 107 = true := by
  decide +kernel
theorem d322 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x322 y322 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c322

def x323 : List ℕ := x322.tail
def y323 : List ℕ := 107 :: y320.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c323 : searchAt [] 8 x323 y323 79 = true := by
  decide +kernel
theorem d323 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x323 y323 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c323

def x324 : List ℕ := x290.tail
def y324 : List ℕ := 79 :: y320.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c324 : searchAt [] 10 x324 y324 43 = true := by
  decide +kernel
theorem d324 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x324 y324 43 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c324

def x325 : List ℕ := x324
def y325 : List ℕ := y320.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c325 : searchAt [(x320, y320, 157), (x321, y321, 127), (x322, y322, 107), (x323, y323, 79), (x324, y324, 43)] 14 x325 y325 43 = true := by
  decide +kernel
theorem d325 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x325 y325 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d320 C
    · exact d321 C
    · exact d322 C
    · exact d323 C
    · exact d324 C
    ) _ _ _ _ (by norm_num) c325

def x326 : List ℕ := x324
def y326 : List ℕ := y310.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c326 : searchAt [(x310, y310, 283), (x311, y311, 157), (x312, y312, 127), (x313, y313, 107), (x314, y314, 79), (x315, y315, 71), (x319, y319, 61), (x325, y325, 43)] 13 x326 y326 43 = true := by
  decide +kernel
theorem d326 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x326 y326 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d310 C
    · exact d311 C
    · exact d312 C
    · exact d313 C
    · exact d314 C
    · exact d315 C
    · exact d319 C
    · exact d325 C
    ) _ _ _ _ (by norm_num) c326

def x327 : List ℕ := x324
def y327 : List ℕ := y326.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c327 : searchAt [(x295, y295, 313), (x296, y296, 283), (x297, y297, 211), (x298, y298, 157), (x299, y299, 127), (x300, y300, 79), (x301, y301, 71), (x304, y304, 61), (x309, y309, 53), (x326, y326, 43)] 16 x327 y327 43 = true := by
  decide +kernel
theorem d327 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x327 y327 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d295 C
    · exact d296 C
    · exact d297 C
    · exact d298 C
    · exact d299 C
    · exact d300 C
    · exact d301 C
    · exact d304 C
    · exact d309 C
    · exact d326 C
    ) _ _ _ _ (by norm_num) c327

def x328 : List ℕ := [71, 61, 53, 47, 31, 11, 5]
def y328 : List ℕ := [211, 127, 109, 79, 59, 43] ++ y294.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c328 : searchAt [] 3 x328 y328 141 = true := by
  decide +kernel
theorem d328 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x328 y328 141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c328

def x329 : List ℕ := [191, 157, 131, 79] ++ x328.tail
def y329 : List ℕ := [211, 127, 71] ++ y328.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c329 : searchAt [] 4 x329 y329 191 = true := by
  decide +kernel
theorem d329 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x329 y329 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c329

def x330 : List ℕ := x329.tail
def y330 : List ℕ := 191 :: y329.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c330 : searchAt [] 5 x330 y330 157 = true := by
  decide +kernel
theorem d330 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x330 y330 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c330

def x331 : List ℕ := x330.tail
def y331 : List ℕ := 157 :: y329.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c331 : searchAt [] 5 x331 y331 131 = true := by
  decide +kernel
theorem d331 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x331 y331 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c331

def x332 : List ℕ := x331.tail
def y332 : List ℕ := 131 :: y329.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c332 : searchAt [] 11 x332 y332 79 = true := by
  decide +kernel
theorem d332 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x332 y332 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c332

def x333 : List ℕ := x328.tail
def y333 : List ℕ := 79 :: y329.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c333 : searchAt [] 15 x333 y333 61 = true := by
  decide +kernel
theorem d333 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x333 y333 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c333

def x334 : List ℕ := x333
def y334 : List ℕ := y333.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c334 : searchAt [(x329, y329, 191), (x330, y330, 157), (x331, y331, 131), (x332, y332, 79), (x333, y333, 61)] 14 x334 y334 61 = true := by
  decide +kernel
theorem d334 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x334 y334 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d329 C
    · exact d330 C
    · exact d331 C
    · exact d332 C
    · exact d333 C
    ) _ _ _ _ (by norm_num) c334

def x335 : List ℕ := 79 :: x333.tail
def y335 : List ℕ := [131, 127, 71, 61] ++ y334.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c335 : searchAt [] 3 x335 y335 79 = true := by
  decide +kernel
theorem d335 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x335 y335 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c335

def x336 : List ℕ := x333.tail
def y336 : List ℕ := 79 :: y335.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c336 : searchAt [] 13 x336 y336 53 = true := by
  decide +kernel
theorem d336 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x336 y336 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c336

def x337 : List ℕ := x336
def y337 : List ℕ := y335.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c337 : searchAt [(x335, y335, 79), (x336, y336, 53)] 14 x337 y337 53 = true := by
  decide +kernel
theorem d337 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x337 y337 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d335 C
    · exact d336 C
    ) _ _ _ _ (by norm_num) c337

def x338 : List ℕ := [263, 71, 59, 47, 31, 11, 5]
def y338 : List ℕ := [197, 191, 131, 127, 61, 53] ++ y329.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c338 : searchAt [] 2 x338 y338 263 = true := by
  decide +kernel
theorem d338 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x338 y338 263 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c338

def x339 : List ℕ := x338.tail
def y339 : List ℕ := 263 :: y338
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c339 : searchAt [] 3 x339 y339 141 = true := by
  decide +kernel
theorem d339 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x339 y339 141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c339

def x340 : List ℕ := x339.tail
def y340 : List ℕ := 71 :: y338.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c340 : searchAt [] 9 x340 y340 59 = true := by
  decide +kernel
theorem d340 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x340 y340 59 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c340

def x341 : List ℕ := [191, 131, 79, 71, 61, 47, 31, 11, 5]
def y341 : List ℕ := [157, 127, 107, 59] ++ y340.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c341 : searchAt [] 5 x341 y341 191 = true := by
  decide +kernel
theorem d341 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x341 y341 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c341

def x342 : List ℕ := x341.tail
def y342 : List ℕ := 191 :: y341
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c342 : searchAt [] 3 x342 y342 131 = true := by
  decide +kernel
theorem d342 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x342 y342 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c342

def x343 : List ℕ := x342.tail
def y343 : List ℕ := 131 :: y341.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c343 : searchAt [] 11 x343 y343 79 = true := by
  decide +kernel
theorem d343 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x343 y343 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c343

def x344 : List ℕ := x343.tail
def y344 : List ℕ := 79 :: y341.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c344 : searchAt [] 16 x344 y344 71 = true := by
  decide +kernel
theorem d344 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x344 y344 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c344

def x345 : List ℕ := [197, 157, 127, 79] ++ x344.tail
def y345 : List ℕ := [281, 191, 131, 107, 71] ++ y344.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c345 : searchAt [] 5 x345 y345 197 = true := by
  decide +kernel
theorem d345 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x345 y345 197 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c345

def x346 : List ℕ := x345.tail
def y346 : List ℕ := 197 :: y345.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c346 : searchAt [] 5 x346 y346 157 = true := by
  decide +kernel
theorem d346 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x346 y346 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c346

def x347 : List ℕ := x346.tail
def y347 : List ℕ := 157 :: y345.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c347 : searchAt [] 7 x347 y347 127 = true := by
  decide +kernel
theorem d347 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x347 y347 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c347

def x348 : List ℕ := x347.tail
def y348 : List ℕ := 127 :: y345.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c348 : searchAt [] 11 x348 y348 79 = true := by
  decide +kernel
theorem d348 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x348 y348 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c348

def x349 : List ℕ := 127 :: x344.tail
def y349 : List ℕ := [191, 179, 131, 109, 107, 89, 79] ++ y345.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c349 : searchAt [] 5 x349 y349 127 = true := by
  decide +kernel
theorem d349 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x349 y349 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c349

def x350 : List ℕ := x344.tail
def y350 : List ℕ := 127 :: y349.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c350 : searchAt [] 8 x350 y350 121 = true := by
  decide +kernel
theorem d350 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x350 y350 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c350

def x351 : List ℕ := x350
def y351 : List ℕ := y350.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c351 : searchAt [(x349, y349, 127), (x350, y350, 121)] 17 x351 y351 61 = true := by
  decide +kernel
theorem d351 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x351 y351 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d349 C
    · exact d350 C
    ) _ _ _ _ (by norm_num) c351

def x352 : List ℕ := x350
def y352 : List ℕ := y351.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c352 : searchAt [(x345, y345, 197), (x346, y346, 157), (x347, y347, 127), (x348, y348, 79), (x351, y351, 61)] 13 x352 y352 61 = true := by
  decide +kernel
theorem d352 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x352 y352 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d345 C
    · exact d346 C
    · exact d347 C
    · exact d348 C
    · exact d351 C
    ) _ _ _ _ (by norm_num) c352

def x353 : List ℕ := [79, 71, 47, 31, 11, 5]
def y353 : List ℕ := [283, 281, 263, 197, 191, 157, 131, 127, 107, 61] ++ y344.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c353 : searchAt [] 2 x353 y353 313 = true := by
  decide +kernel
theorem d353 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x353 y353 313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c353

def x354 : List ℕ := x353.tail
def y354 : List ℕ := [79, 61] ++ y344.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c354 : searchAt [] 15 x354 y354 71 = true := by
  decide +kernel
theorem d354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x354 y354 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c354

def x355 : List ℕ := [157, 79, 47, 31, 11, 5]
def y355 : List ℕ := [281, 263, 197, 191, 131, 127, 107, 71] ++ y354.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c355 : searchAt [] 3 x355 y355 157 = true := by
  decide +kernel
theorem d355 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x355 y355 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c355

def x356 : List ℕ := x355.tail
def y356 : List ℕ := 157 :: y355.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c356 : searchAt [] 7 x356 y356 157 = true := by
  decide +kernel
theorem d356 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x356 y356 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c356

def x357 : List ℕ := x336.tail
def y357 : List ℕ := 79 :: y356.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c357 : searchAt [] 13 x357 y357 47 = true := by
  decide +kernel
theorem d357 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x357 y357 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c357

def x358 : List ℕ := x357
def y358 : List ℕ := y357.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c358 : searchAt [(x355, y355, 157), (x356, y356, 157), (x357, y357, 47)] 13 x358 y358 47 = true := by
  decide +kernel
theorem d358 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x358 y358 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d355 C
    · exact d356 C
    · exact d357 C
    ) _ _ _ _ (by norm_num) c358

def x359 : List ℕ := x357
def y359 : List ℕ := y354.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c359 : searchAt [(x353, y353, 313), (x354, y354, 71), (x358, y358, 47)] 15 x359 y359 47 = true := by
  decide +kernel
theorem d359 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x359 y359 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d353 C
    · exact d354 C
    · exact d358 C
    ) _ _ _ _ (by norm_num) c359

def x360 : List ℕ := x357
def y360 : List ℕ := y344.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c360 : searchAt [(x341, y341, 191), (x342, y342, 131), (x343, y343, 79), (x344, y344, 71), (x352, y352, 61), (x359, y359, 47)] 16 x360 y360 47 = true := by
  decide +kernel
theorem d360 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x360 y360 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d341 C
    · exact d342 C
    · exact d343 C
    · exact d344 C
    · exact d352 C
    · exact d359 C
    ) _ _ _ _ (by norm_num) c360

def x361 : List ℕ := x357
def y361 : List ℕ := y360.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c361 : searchAt [(x338, y338, 263), (x339, y339, 141), (x340, y340, 59), (x360, y360, 47)] 15 x361 y361 47 = true := by
  decide +kernel
theorem d361 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x361 y361 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d338 C
    · exact d339 C
    · exact d340 C
    · exact d360 C
    ) _ _ _ _ (by norm_num) c361

def x362 : List ℕ := [157, 131, 79, 71, 61, 53, 31, 11, 5]
def y362 : List ℕ := [127, 59, 47] ++ y361.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c362 : searchAt [] 2 x362 y362 157 = true := by
  decide +kernel
theorem d362 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x362 y362 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c362

def x363 : List ℕ := x362.tail
def y363 : List ℕ := 157 :: y362
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c363 : searchAt [] 4 x363 y363 131 = true := by
  decide +kernel
theorem d363 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x363 y363 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c363

def x364 : List ℕ := x363.tail
def y364 : List ℕ := 131 :: y362
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c364 : searchAt [] 3 x364 y364 79 = true := by
  decide +kernel
theorem d364 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x364 y364 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c364

def x365 : List ℕ := x364.tail
def y365 : List ℕ := 79 :: y362.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c365 : searchAt [] 9 x365 y365 71 = true := by
  decide +kernel
theorem d365 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x365 y365 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c365

def x366 : List ℕ := [191, 131, 127] ++ x365.tail
def y366 : List ℕ := [179, 109, 107, 89, 79, 71] ++ y362.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c366 : searchAt [] 2 x366 y366 191 = true := by
  decide +kernel
theorem d366 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x366 y366 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c366

def x367 : List ℕ := x366.tail
def y367 : List ℕ := 191 :: y366
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c367 : searchAt [] 5 x367 y367 131 = true := by
  decide +kernel
theorem d367 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x367 y367 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c367

def x368 : List ℕ := x367.tail
def y368 : List ℕ := 131 :: y366.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c368 : searchAt [] 8 x368 y368 127 = true := by
  decide +kernel
theorem d368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x368 y368 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c368

def x369 : List ℕ := x365.tail
def y369 : List ℕ := 127 :: y366.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c369 : searchAt [] 9 x369 y369 121 = true := by
  decide +kernel
theorem d369 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x369 y369 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c369

def x370 : List ℕ := x369
def y370 : List ℕ := 71 :: y362.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c370 : searchAt [(x366, y366, 191), (x367, y367, 131), (x368, y368, 127), (x369, y369, 121)] 14 x370 y370 61 = true := by
  decide +kernel
theorem d370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x370 y370 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d366 C
    · exact d367 C
    · exact d368 C
    · exact d369 C
    ) _ _ _ _ (by norm_num) c370

def x371 : List ℕ := 107 :: x369.tail
def y371 : List ℕ := [89, 79, 71, 61] ++ y362.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c371 : searchAt [] 2 x371 y371 107 = true := by
  decide +kernel
theorem d371 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x371 y371 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c371

def x372 : List ℕ := x369.tail
def y372 : List ℕ := 107 :: y371
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c372 : searchAt [] 11 x372 y372 105 = true := by
  decide +kernel
theorem d372 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x372 y372 105 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c372

def x373 : List ℕ := x372
def y373 : List ℕ := y371.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c373 : searchAt [(x371, y371, 107), (x372, y372, 105)] 13 x373 y373 53 = true := by
  decide +kernel
theorem d373 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x373 y373 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d371 C
    · exact d372 C
    ) _ _ _ _ (by norm_num) c373

def x374 : List ℕ := [107, 59, 31, 11, 5]
def y374 : List ℕ := [197, 191, 131, 127, 71, 61, 53] ++ y362.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c374 : searchAt [] 2 x374 y374 213 = true := by
  decide +kernel
theorem d374 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x374 y374 213 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c374

def x375 : List ℕ := x374.tail
def y375 : List ℕ := 107 :: y374.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c375 : searchAt [] 8 x375 y375 59 = true := by
  decide +kernel
theorem d375 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x375 y375 59 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c375

def x376 : List ℕ := [71, 61, 31, 11, 5]
def y376 : List ℕ := [79, 59] ++ y375.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c376 : searchAt [] 15 x376 y376 71 = true := by
  decide +kernel
theorem d376 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x376 y376 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c376

def x377 : List ℕ := [131, 127, 107, 61, 31, 11, 5]
def y377 : List ℕ := [179, 109, 89, 79, 71] ++ y376.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c377 : searchAt [] 5 x377 y377 131 = true := by
  decide +kernel
theorem d377 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x377 y377 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c377

def x378 : List ℕ := x377.tail
def y378 : List ℕ := 131 :: y377.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c378 : searchAt [] 7 x378 y378 127 = true := by
  decide +kernel
theorem d378 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x378 y378 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c378

def x379 : List ℕ := x378.tail
def y379 : List ℕ := 127 :: y377.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c379 : searchAt [] 7 x379 y379 107 = true := by
  decide +kernel
theorem d379 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x379 y379 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c379

def x380 : List ℕ := x376.tail
def y380 : List ℕ := 107 :: y377.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c380 : searchAt [] 11 x380 y380 61 = true := by
  decide +kernel
theorem d380 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x380 y380 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c380

def x381 : List ℕ := x380
def y381 : List ℕ := y377.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c381 : searchAt [(x377, y377, 131), (x378, y378, 127), (x379, y379, 107), (x380, y380, 61)] 12 x381 y381 61 = true := by
  decide +kernel
theorem d381 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x381 y381 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d377 C
    · exact d378 C
    · exact d379 C
    · exact d380 C
    ) _ _ _ _ (by norm_num) c381

def x382 : List ℕ := [127, 71, 31, 11, 5]
def y382 : List ℕ := [197, 191, 179, 131, 109, 107, 89, 79, 61] ++ y376.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c382 : searchAt [] 4 x382 y382 127 = true := by
  decide +kernel
theorem d382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x382 y382 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c382

def x383 : List ℕ := x382.tail
def y383 : List ℕ := 127 :: y382.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c383 : searchAt [] 4 x383 y383 71 = true := by
  decide +kernel
theorem d383 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x383 y383 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c383

def x384 : List ℕ := [131, 127, 31, 11, 5]
def y384 : List ℕ := [179, 109, 107, 89, 79, 71, 61] ++ y376.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c384 : searchAt [] 5 x384 y384 131 = true := by
  decide +kernel
theorem d384 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x384 y384 131 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c384

def x385 : List ℕ := x384.tail
def y385 : List ℕ := 131 :: y384.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c385 : searchAt [] 7 x385 y385 127 = true := by
  decide +kernel
theorem d385 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x385 y385 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c385

def x386 : List ℕ := [31, 11, 5]
def y386 : List ℕ := 127 :: y384.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c386 : searchAt [] 8 x386 y386 121 = true := by
  decide +kernel
theorem d386 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x386 y386 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c386

def x387 : List ℕ := x386
def y387 : List ℕ := [71, 61] ++ y376.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c387 : searchAt [(x384, y384, 131), (x385, y385, 127), (x386, y386, 121)] 13 x387 y387 61 = true := by
  decide +kernel
theorem d387 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x387 y387 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d384 C
    · exact d385 C
    · exact d386 C
    ) _ _ _ _ (by norm_num) c387

def x388 : List ℕ := x386
def y388 : List ℕ := y387.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c388 : searchAt [(x382, y382, 127), (x383, y383, 71), (x387, y387, 61)] 13 x388 y388 61 = true := by
  decide +kernel
theorem d388 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x388 y388 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d382 C
    · exact d383 C
    · exact d387 C
    ) _ _ _ _ (by norm_num) c388

def x389 : List ℕ := x386
def y389 : List ℕ := y376.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c389 : searchAt [(x376, y376, 71), (x381, y381, 61), (x388, y388, 61)] 16 x389 y389 31 = true := by
  decide +kernel
theorem d389 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x389 y389 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d376 C
    · exact d381 C
    · exact d388 C
    ) _ _ _ _ (by norm_num) c389

def x390 : List ℕ := x386
def y390 : List ℕ := y389.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c390 : searchAt [(x374, y374, 213), (x375, y375, 59), (x389, y389, 31)] 13 x390 y390 31 = true := by
  decide +kernel
theorem d390 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x390 y390 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d374 C
    · exact d375 C
    · exact d389 C
    ) _ _ _ _ (by norm_num) c390

def x391 : List ℕ := x386
def y391 : List ℕ := y390.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c391 : searchAt [(x362, y362, 157), (x363, y363, 131), (x364, y364, 79), (x365, y365, 71), (x370, y370, 61), (x373, y373, 53), (x390, y390, 31)] 15 x391 y391 31 = true := by
  decide +kernel
theorem d391 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x391 y391 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d362 C
    · exact d363 C
    · exact d364 C
    · exact d365 C
    · exact d370 C
    · exact d373 C
    · exact d390 C
    ) _ _ _ _ (by norm_num) c391

def x392 : List ℕ := x386
def y392 : List ℕ := y361.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c392 : searchAt [(x328, y328, 141), (x334, y334, 61), (x337, y337, 53), (x361, y361, 47), (x391, y391, 31)] 16 x392 y392 31 = true := by
  decide +kernel
theorem d392 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x392 y392 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d328 C
    · exact d334 C
    · exact d337 C
    · exact d361 C
    · exact d391 C
    ) _ _ _ _ (by norm_num) c392

def x393 : List ℕ := [191, 127, 79, 71, 47, 43, 11, 5]
def y393 : List ℕ := [157, 107, 59, 53, 31] ++ y294.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c393 : searchAt [] 2 x393 y393 191 = true := by
  decide +kernel
theorem d393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x393 y393 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c393

def x394 : List ℕ := x393.tail
def y394 : List ℕ := 191 :: y393
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c394 : searchAt [] 3 x394 y394 127 = true := by
  decide +kernel
theorem d394 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x394 y394 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c394

def x395 : List ℕ := x394.tail
def y395 : List ℕ := 127 :: y393.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c395 : searchAt [] 3 x395 y395 79 = true := by
  decide +kernel
theorem d395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x395 y395 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c395

def x396 : List ℕ := x395.tail
def y396 : List ℕ := 79 :: y393.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c396 : searchAt [] 9 x396 y396 71 = true := by
  decide +kernel
theorem d396 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x396 y396 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c396

def x397 : List ℕ := x396.tail
def y397 : List ℕ := 71 :: y396.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c397 : searchAt [] 11 x397 y397 47 = true := by
  decide +kernel
theorem d397 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x397 y397 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c397

def x398 : List ℕ := [127, 43, 11, 5]
def y398 : List ℕ := [239, 191, 179, 107, 89, 79, 71, 59, 53, 47] ++ y393.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c398 : searchAt [] 2 x398 y398 253 = true := by
  decide +kernel
theorem d398 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x398 y398 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c398

def x399 : List ℕ := [43, 11, 5]
def y399 : List ℕ := 127 :: y398.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c399 : searchAt [] 3 x399 y399 85 = true := by
  decide +kernel
theorem d399 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x399 y399 85 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c399

def x400 : List ℕ := x399
def y400 : List ℕ := 47 :: y393.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c400 : searchAt [(x398, y398, 253), (x399, y399, 85)] 14 x400 y400 43 = true := by
  decide +kernel
theorem d400 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x400 y400 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d398 C
    · exact d399 C
    ) _ _ _ _ (by norm_num) c400

def x401 : List ℕ := [89, 47, 11, 5]
def y401 : List ℕ := [107, 79, 71, 59, 53, 43] ++ y400.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c401 : searchAt [] 5 x401 y401 89 = true := by
  decide +kernel
theorem d401 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x401 y401 89 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c401

def x402 : List ℕ := [47, 11, 5]
def y402 : List ℕ := 89 :: y401.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c402 : searchAt [] 12 x402 y402 47 = true := by
  decide +kernel
theorem d402 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x402 y402 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c402

def x403 : List ℕ := [11, 5]
def y403 : List ℕ := [47, 43] ++ y400.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c403 : searchAt [] 13 x403 y403 41 = true := by
  decide +kernel
theorem d403 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x403 y403 41 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c403

def x404 : List ℕ := x403
def y404 : List ℕ := y403.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c404 : searchAt [(x401, y401, 89), (x402, y402, 47), (x403, y403, 41)] 14 x404 y404 41 = true := by
  decide +kernel
theorem d404 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x404 y404 41 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d401 C
    · exact d402 C
    · exact d403 C
    ) _ _ _ _ (by norm_num) c404

def x405 : List ℕ := x403
def y405 : List ℕ := y400.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c405 : searchAt [(x393, y393, 191), (x394, y394, 127), (x395, y395, 79), (x396, y396, 71), (x397, y397, 47), (x400, y400, 43), (x404, y404, 41)] 17 x405 y405 21 = true := by
  decide +kernel
theorem d405 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x405 y405 21 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d393 C
    · exact d394 C
    · exact d395 C
    · exact d396 C
    · exact d397 C
    · exact d400 C
    · exact d404 C
    ) _ _ _ _ (by norm_num) c405

def x406 : List ℕ := x403
def y406 : List ℕ := y294.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c406 : searchAt [(x241, y241, 421), (x242, y242, 283), (x243, y243, 211), (x244, y244, 157), (x245, y245, 127), (x246, y246, 79), (x247, y247, 71), (x255, y255, 61), (x262, y262, 53), (x294, y294, 47), (x327, y327, 43), (x392, y392, 31), (x405, y405, 21)] 20 x406 y406 21 = true := by
  decide +kernel
theorem d406 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x406 y406 21 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d241 C
    · exact d242 C
    · exact d243 C
    · exact d244 C
    · exact d245 C
    · exact d246 C
    · exact d247 C
    · exact d255 C
    · exact d262 C
    · exact d294 C
    · exact d327 C
    · exact d392 C
    · exact d405 C
    ) _ _ _ _ (by norm_num) c406

def x407 : List ℕ := x403
def y407 : List ℕ := y181.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c407 : searchAt [(x180, y180, 253), (x181, y181, 121), (x182, y182, 53), (x203, y203, 47), (x212, y212, 43), (x234, y234, 31), (x240, y240, 29), (x406, y406, 21)] 22 x407 y407 21 = true := by
  decide +kernel
theorem d407 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x407 y407 21 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d180 C
    · exact d181 C
    · exact d182 C
    · exact d203 C
    · exact d212 C
    · exact d234 C
    · exact d240 C
    · exact d406 C
    ) _ _ _ _ (by norm_num) c407

def x408 : List ℕ := x403
def y408 : List ℕ := y98.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c408 : searchAt [(x97, y97, 253), (x98, y98, 71), (x101, y101, 47), (x104, y104, 43), (x115, y115, 29), (x179, y179, 23), (x407, y407, 21)] 24 x408 y408 11 = true := by
  decide +kernel
theorem d408 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x408 y408 11 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d97 C
    · exact d98 C
    · exact d101 C
    · exact d104 C
    · exact d115 C
    · exact d179 C
    · exact d407 C
    ) _ _ _ _ (by norm_num) c408

def x409 : List ℕ := [73, 71, 61, 53, 47, 37, 31, 23, 19, 5]
def y409 : List ℕ := [127, 11] ++ y6.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c409 : searchAt [] 9 x409 y409 73 = true := by
  decide +kernel
theorem d409 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x409 y409 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c409

def x410 : List ℕ := x409.tail
def y410 : List ℕ := 73 :: y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c410 : searchAt [] 9 x410 y410 71 = true := by
  decide +kernel
theorem d410 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x410 y410 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c410

def x411 : List ℕ := [383, 367, 211, 191, 127, 73] ++ x410.tail
def y411 : List ℕ := [421, 281, 137, 71] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c411 : searchAt [] 6 x411 y411 383 = true := by
  decide +kernel
theorem d411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x411 y411 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c411

def x412 : List ℕ := x411.tail
def y412 : List ℕ := 383 :: y411.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c412 : searchAt [] 9 x412 y412 367 = true := by
  decide +kernel
theorem d412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x412 y412 367 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c412

def x413 : List ℕ := x412.tail
def y413 : List ℕ := 367 :: y411.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c413 : searchAt [] 7 x413 y413 211 = true := by
  decide +kernel
theorem d413 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x413 y413 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c413

def x414 : List ℕ := x413.tail
def y414 : List ℕ := 211 :: y411.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c414 : searchAt [] 10 x414 y414 191 = true := by
  decide +kernel
theorem d414 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x414 y414 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c414

def x415 : List ℕ := x414.tail
def y415 : List ℕ := 191 :: y414.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c415 : searchAt [] 13 x415 y415 127 = true := by
  decide +kernel
theorem d415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x415 y415 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c415

def x416 : List ℕ := x415.tail
def y416 : List ℕ := 127 :: y411.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c416 : searchAt [] 11 x416 y416 73 = true := by
  decide +kernel
theorem d416 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x416 y416 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c416

def x417 : List ℕ := 191 :: x410.tail
def y417 : List ℕ := [317, 281, 211, 137, 127, 73] ++ y416.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c417 : searchAt [] 4 x417 y417 191 = true := by
  decide +kernel
theorem d417 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x417 y417 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c417

def x418 : List ℕ := x410.tail
def y418 : List ℕ := 191 :: y417.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c418 : searchAt [] 7 x418 y418 121 = true := by
  decide +kernel
theorem d418 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x418 y418 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c418

def x419 : List ℕ := x418
def y419 : List ℕ := y418.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c419 : searchAt [(x417, y417, 191), (x418, y418, 121)] 15 x419 y419 61 = true := by
  decide +kernel
theorem d419 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x419 y419 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d417 C
    · exact d418 C
    ) _ _ _ _ (by norm_num) c419

def x420 : List ℕ := x418
def y420 : List ℕ := y416.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c420 : searchAt [(x411, y411, 383), (x412, y412, 367), (x413, y413, 211), (x414, y414, 191), (x415, y415, 127), (x416, y416, 73), (x419, y419, 61)] 15 x420 y420 61 = true := by
  decide +kernel
theorem d420 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x420 y420 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d411 C
    · exact d412 C
    · exact d413 C
    · exact d414 C
    · exact d415 C
    · exact d416 C
    · exact d419 C
    ) _ _ _ _ (by norm_num) c420

def x421 : List ℕ := [137, 73] ++ x418.tail
def y421 : List ℕ := [191, 127, 71, 61] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c421 : searchAt [] 6 x421 y421 137 = true := by
  decide +kernel
theorem d421 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x421 y421 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c421

def x422 : List ℕ := x421.tail
def y422 : List ℕ := 137 :: y421.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c422 : searchAt [] 9 x422 y422 73 = true := by
  decide +kernel
theorem d422 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x422 y422 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c422

def x423 : List ℕ := x418.tail
def y423 : List ℕ := 73 :: y421.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c423 : searchAt [] 11 x423 y423 53 = true := by
  decide +kernel
theorem d423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x423 y423 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c423

def x424 : List ℕ := x423
def y424 : List ℕ := y421.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c424 : searchAt [(x421, y421, 137), (x422, y422, 73), (x423, y423, 53)] 14 x424 y424 53 = true := by
  decide +kernel
theorem d424 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x424 y424 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d421 C
    · exact d422 C
    · exact d423 C
    ) _ _ _ _ (by norm_num) c424

def x425 : List ℕ := [383, 283, 137, 127, 73, 71, 61] ++ x423.tail
def y425 : List ℕ := [761, 751, 563, 547, 487, 281, 191, 107, 53] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c425 : searchAt [] 3 x425 y425 383 = true := by
  decide +kernel
theorem d425 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x425 y425 383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c425

def x426 : List ℕ := x425.tail
def y426 : List ℕ := [383, 281, 191, 107, 53] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c426 : searchAt [] 6 x426 y426 283 = true := by
  decide +kernel
theorem d426 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x426 y426 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c426

def x427 : List ℕ := x426.tail
def y427 : List ℕ := 283 :: y426.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c427 : searchAt [] 5 x427 y427 273 = true := by
  decide +kernel
theorem d427 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x427 y427 273 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c427

def x428 : List ℕ := [367, 283, 281] ++ x427.tail
def y428 : List ℕ := [487, 383, 191, 137] ++ y426.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c428 : searchAt [] 3 x428 y428 367 = true := by
  decide +kernel
theorem d428 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x428 y428 367 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c428

def x429 : List ℕ := x428.tail
def y429 : List ℕ := 367 :: y428.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c429 : searchAt [] 5 x429 y429 283 = true := by
  decide +kernel
theorem d429 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x429 y429 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c429

def x430 : List ℕ := x429.tail
def y430 : List ℕ := 283 :: y429.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c430 : searchAt [] 6 x430 y430 281 = true := by
  decide +kernel
theorem d430 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x430 y430 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c430

def x431 : List ℕ := x427.tail
def y431 : List ℕ := 281 :: y429.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c431 : searchAt [] 11 x431 y431 253 = true := by
  decide +kernel
theorem d431 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x431 y431 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c431

def x432 : List ℕ := x431
def y432 : List ℕ := y428.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c432 : searchAt [(x428, y428, 367), (x429, y429, 283), (x430, y430, 281), (x431, y431, 253)] 13 x432 y432 127 = true := by
  decide +kernel
theorem d432 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x432 y432 127 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d428 C
    · exact d429 C
    · exact d430 C
    · exact d431 C
    ) _ _ _ _ (by norm_num) c432

def x433 : List ℕ := x431.tail
def y433 : List ℕ := 127 :: y432.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c433 : searchAt [] 13 x433 y433 73 = true := by
  decide +kernel
theorem d433 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x433 y433 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c433

def x434 : List ℕ := [443, 283, 127] ++ x433.tail
def y434 : List ℕ := [431, 383, 367, 281, 191, 137, 107, 73] ++ y426.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c434 : searchAt [] 2 x434 y434 443 = true := by
  decide +kernel
theorem d434 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x434 y434 443 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c434

def x435 : List ℕ := x434.tail
def y435 : List ℕ := 443 :: y434
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c435 : searchAt [] 5 x435 y435 283 = true := by
  decide +kernel
theorem d435 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x435 y435 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c435

def x436 : List ℕ := x435.tail
def y436 : List ℕ := 283 :: y434.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c436 : searchAt [] 8 x436 y436 253 = true := by
  decide +kernel
theorem d436 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x436 y436 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c436

def x437 : List ℕ := x433.tail
def y437 : List ℕ := 127 :: y436.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c437 : searchAt [] 9 x437 y437 71 = true := by
  decide +kernel
theorem d437 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x437 y437 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c437

def x438 : List ℕ := x437
def y438 : List ℕ := y437.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c438 : searchAt [(x434, y434, 443), (x435, y435, 283), (x436, y436, 253), (x437, y437, 71)] 15 x438 y438 71 = true := by
  decide +kernel
theorem d438 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x438 y438 71 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d434 C
    · exact d435 C
    · exact d436 C
    · exact d437 C
    ) _ _ _ _ (by norm_num) c438

def x439 : List ℕ := [487, 281, 127, 73] ++ x437.tail
def y439 : List ℕ := [431, 383, 367, 191, 137, 107, 71] ++ y438.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c439 : searchAt [] 2 x439 y439 487 = true := by
  decide +kernel
theorem d439 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x439 y439 487 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c439

def x440 : List ℕ := x439.tail
def y440 : List ℕ := 487 :: y439
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c440 : searchAt [] 3 x440 y440 281 = true := by
  decide +kernel
theorem d440 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x440 y440 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c440

def x441 : List ℕ := x440.tail
def y441 : List ℕ := 281 :: y439.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c441 : searchAt [] 7 x441 y441 253 = true := by
  decide +kernel
theorem d441 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x441 y441 253 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c441

def x442 : List ℕ := x441.tail
def y442 : List ℕ := 127 :: y441.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c442 : searchAt [] 8 x442 y442 73 = true := by
  decide +kernel
theorem d442 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x442 y442 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c442

def x443 : List ℕ := x437.tail
def y443 : List ℕ := 73 :: y441.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c443 : searchAt [] 15 x443 y443 61 = true := by
  decide +kernel
theorem d443 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x443 y443 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c443

def x444 : List ℕ := x443
def y444 : List ℕ := y443.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c444 : searchAt [(x439, y439, 487), (x440, y440, 281), (x441, y441, 253), (x442, y442, 73), (x443, y443, 61)] 14 x444 y444 61 = true := by
  decide +kernel
theorem d444 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x444 y444 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d439 C
    · exact d440 C
    · exact d441 C
    · exact d442 C
    · exact d443 C
    ) _ _ _ _ (by norm_num) c444

def x445 : List ℕ := [73, 71] ++ x423.tail
def y445 : List ℕ := [137, 127, 107, 61] ++ y438.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c445 : searchAt [] 7 x445 y445 145 = true := by
  decide +kernel
theorem d445 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x445 y445 145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c445

def x446 : List ℕ := x445.tail
def y446 : List ℕ := 73 :: y445.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c446 : searchAt [] 11 x446 y446 71 = true := by
  decide +kernel
theorem d446 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x446 y446 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c446

def x447 : List ℕ := [367, 191, 127] ++ x423.tail
def y447 : List ℕ := [281, 137, 107, 73, 71] ++ y446.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c447 : searchAt [] 2 x447 y447 367 = true := by
  decide +kernel
theorem d447 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x447 y447 367 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c447

def x448 : List ℕ := x447.tail
def y448 : List ℕ := 367 :: y447
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c448 : searchAt [] 3 x448 y448 191 = true := by
  decide +kernel
theorem d448 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x448 y448 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c448

def x449 : List ℕ := x448.tail
def y449 : List ℕ := 191 :: y447.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c449 : searchAt [] 3 x449 y449 127 = true := by
  decide +kernel
theorem d449 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x449 y449 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c449

def x450 : List ℕ := x423.tail
def y450 : List ℕ := 127 :: y447.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c450 : searchAt [] 8 x450 y450 93 = true := by
  decide +kernel
theorem d450 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x450 y450 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c450

def x451 : List ℕ := x450
def y451 : List ℕ := y447.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c451 : searchAt [(x447, y447, 367), (x448, y448, 191), (x449, y449, 127), (x450, y450, 93)] 13 x451 y451 47 = true := by
  decide +kernel
theorem d451 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x451 y451 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d447 C
    · exact d448 C
    · exact d449 C
    · exact d450 C
    ) _ _ _ _ (by norm_num) c451

def x452 : List ℕ := x450
def y452 : List ℕ := y446.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c452 : searchAt [(x445, y445, 145), (x446, y446, 71), (x451, y451, 47)] 17 x452 y452 47 = true := by
  decide +kernel
theorem d452 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x452 y452 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d445 C
    · exact d446 C
    · exact d451 C
    ) _ _ _ _ (by norm_num) c452

def x453 : List ℕ := x450
def y453 : List ℕ := y438.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c453 : searchAt [(x425, y425, 383), (x426, y426, 283), (x427, y427, 273), (x432, y432, 127), (x433, y433, 73), (x438, y438, 71), (x444, y444, 61), (x452, y452, 47)] 18 x453 y453 47 = true := by
  decide +kernel
theorem d453 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x453 y453 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d425 C
    · exact d426 C
    · exact d427 C
    · exact d432 C
    · exact d433 C
    · exact d438 C
    · exact d444 C
    · exact d452 C
    ) _ _ _ _ (by norm_num) c453

def x454 : List ℕ := [211, 73, 71, 61, 53] ++ x450.tail
def y454 : List ℕ := [191, 137, 127, 47] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c454 : searchAt [] 6 x454 y454 211 = true := by
  decide +kernel
theorem d454 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x454 y454 211 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c454

def x455 : List ℕ := x454.tail
def y455 : List ℕ := 211 :: y454
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c455 : searchAt [] 4 x455 y455 145 = true := by
  decide +kernel
theorem d455 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x455 y455 145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c455

def x456 : List ℕ := x455.tail
def y456 : List ℕ := 73 :: y454.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c456 : searchAt [] 10 x456 y456 71 = true := by
  decide +kernel
theorem d456 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x456 y456 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c456

def x457 : List ℕ := [191, 137, 127] ++ x456.tail
def y457 : List ℕ := [317, 211, 107, 73, 71] ++ y456.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c457 : searchAt [] 2 x457 y457 381 = true := by
  decide +kernel
theorem d457 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x457 y457 381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c457

def x458 : List ℕ := x457.tail
def y458 : List ℕ := 191 :: y457.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c458 : searchAt [] 5 x458 y458 137 = true := by
  decide +kernel
theorem d458 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x458 y458 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c458

def x459 : List ℕ := x458.tail
def y459 : List ℕ := 137 :: y458.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c459 : searchAt [] 7 x459 y459 127 = true := by
  decide +kernel
theorem d459 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x459 y459 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c459

def x460 : List ℕ := x456.tail
def y460 : List ℕ := 127 :: y458.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c460 : searchAt [] 6 x460 y460 121 = true := by
  decide +kernel
theorem d460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x460 y460 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c460

def x461 : List ℕ := x460
def y461 : List ℕ := y457.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c461 : searchAt [(x457, y457, 381), (x458, y458, 137), (x459, y459, 127), (x460, y460, 121)] 12 x461 y461 61 = true := by
  decide +kernel
theorem d461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x461 y461 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d457 C
    · exact d458 C
    · exact d459 C
    · exact d460 C
    ) _ _ _ _ (by norm_num) c461

def x462 : List ℕ := [317, 191, 127, 73] ++ x460.tail
def y462 : List ℕ := [211, 137, 107, 71, 61] ++ y456.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c462 : searchAt [] 2 x462 y462 317 = true := by
  decide +kernel
theorem d462 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x462 y462 317 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c462

def x463 : List ℕ := x462.tail
def y463 : List ℕ := 317 :: y462
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c463 : searchAt [] 4 x463 y463 191 = true := by
  decide +kernel
theorem d463 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x463 y463 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c463

def x464 : List ℕ := x463.tail
def y464 : List ℕ := 191 :: y462.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c464 : searchAt [] 6 x464 y464 127 = true := by
  decide +kernel
theorem d464 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x464 y464 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c464

def x465 : List ℕ := x464.tail
def y465 : List ℕ := 127 :: y462.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c465 : searchAt [] 7 x465 y465 73 = true := by
  decide +kernel
theorem d465 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x465 y465 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c465

def x466 : List ℕ := x460.tail
def y466 : List ℕ := 73 :: y462.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c466 : searchAt [] 11 x466 y466 53 = true := by
  decide +kernel
theorem d466 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x466 y466 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c466

def x467 : List ℕ := x466
def y467 : List ℕ := y462.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c467 : searchAt [(x462, y462, 317), (x463, y463, 191), (x464, y464, 127), (x465, y465, 73), (x466, y466, 53)] 12 x467 y467 53 = true := by
  decide +kernel
theorem d467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x467 y467 53 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d462 C
    · exact d463 C
    · exact d464 C
    · exact d465 C
    · exact d466 C
    ) _ _ _ _ (by norm_num) c467

def x468 : List ℕ := [191, 137, 127, 71, 61] ++ x450.tail
def y468 : List ℕ := [283, 107, 73, 53] ++ y456.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c468 : searchAt [] 3 x468 y468 191 = true := by
  decide +kernel
theorem d468 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x468 y468 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c468

def x469 : List ℕ := x468.tail
def y469 : List ℕ := 191 :: y468.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c469 : searchAt [] 3 x469 y469 137 = true := by
  decide +kernel
theorem d469 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x469 y469 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c469

def x470 : List ℕ := x469.tail
def y470 : List ℕ := 137 :: y468.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c470 : searchAt [] 6 x470 y470 127 = true := by
  decide +kernel
theorem d470 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x470 y470 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c470

def x471 : List ℕ := x470.tail
def y471 : List ℕ := 127 :: y468.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c471 : searchAt [] 8 x471 y471 71 = true := by
  decide +kernel
theorem d471 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x471 y471 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c471

def x472 : List ℕ := x471.tail
def y472 : List ℕ := 71 :: y468.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c472 : searchAt [] 10 x472 y472 61 = true := by
  decide +kernel
theorem d472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x472 y472 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c472

def x473 : List ℕ := [191, 137, 107, 73] ++ x450.tail
def y473 : List ℕ := [127, 71, 61] ++ y472.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c473 : searchAt [] 2 x473 y473 191 = true := by
  decide +kernel
theorem d473 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x473 y473 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c473

def x474 : List ℕ := x473.tail
def y474 : List ℕ := 191 :: y473
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c474 : searchAt [] 3 x474 y474 137 = true := by
  decide +kernel
theorem d474 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x474 y474 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c474

def x475 : List ℕ := x474.tail
def y475 : List ℕ := 137 :: y473
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c475 : searchAt [] 4 x475 y475 107 = true := by
  decide +kernel
theorem d475 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x475 y475 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c475

def x476 : List ℕ := x475.tail
def y476 : List ℕ := 107 :: y473.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c476 : searchAt [] 7 x476 y476 73 = true := by
  decide +kernel
theorem d476 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x476 y476 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c476

def x477 : List ℕ := x450.tail
def y477 : List ℕ := 73 :: y473.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c477 : searchAt [] 8 x477 y477 73 = true := by
  decide +kernel
theorem d477 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x477 y477 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c477

def x478 : List ℕ := x477
def y478 : List ℕ := y473.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c478 : searchAt [(x473, y473, 191), (x474, y474, 137), (x475, y475, 107), (x476, y476, 73), (x477, y477, 73)] 12 x478 y478 37 = true := by
  decide +kernel
theorem d478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x478 y478 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d473 C
    · exact d474 C
    · exact d475 C
    · exact d476 C
    · exact d477 C
    ) _ _ _ _ (by norm_num) c478

def x479 : List ℕ := x477
def y479 : List ℕ := y472.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c479 : searchAt [(x468, y468, 191), (x469, y469, 137), (x470, y470, 127), (x471, y471, 71), (x472, y472, 61), (x478, y478, 37)] 16 x479 y479 37 = true := by
  decide +kernel
theorem d479 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x479 y479 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d468 C
    · exact d469 C
    · exact d470 C
    · exact d471 C
    · exact d472 C
    · exact d478 C
    ) _ _ _ _ (by norm_num) c479

def x480 : List ℕ := x477
def y480 : List ℕ := y456.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c480 : searchAt [(x454, y454, 211), (x455, y455, 145), (x456, y456, 71), (x461, y461, 61), (x467, y467, 53), (x479, y479, 37)] 17 x480 y480 37 = true := by
  decide +kernel
theorem d480 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x480 y480 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d454 C
    · exact d455 C
    · exact d456 C
    · exact d461 C
    · exact d467 C
    · exact d479 C
    ) _ _ _ _ (by norm_num) c480

def x481 : List ℕ := [191, 151, 127, 61, 53, 47, 31, 23, 19, 5]
def y481 : List ℕ := [367, 317, 281, 211, 137, 113, 71, 37] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c481 : searchAt [] 3 x481 y481 191 = true := by
  decide +kernel
theorem d481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x481 y481 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c481

def x482 : List ℕ := x481.tail
def y482 : List ℕ := 191 :: y481.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c482 : searchAt [] 7 x482 y482 151 = true := by
  decide +kernel
theorem d482 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x482 y482 151 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c482

def x483 : List ℕ := x482.tail
def y483 : List ℕ := 151 :: y482.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c483 : searchAt [] 9 x483 y483 127 = true := by
  decide +kernel
theorem d483 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x483 y483 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c483

def x484 : List ℕ := x483.tail
def y484 : List ℕ := 127 :: y482.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c484 : searchAt [] 8 x484 y484 121 = true := by
  decide +kernel
theorem d484 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x484 y484 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c484

def x485 : List ℕ := x484.tail
def y485 : List ℕ := 61 :: y482.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c485 : searchAt [] 14 x485 y485 53 = true := by
  decide +kernel
theorem d485 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x485 y485 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c485

def x486 : List ℕ := [283, 151, 137, 71, 61] ++ x485.tail
def y486 : List ℕ := [281, 191, 127, 113, 107, 53] ++ y485.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c486 : searchAt [] 2 x486 y486 283 = true := by
  decide +kernel
theorem d486 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x486 y486 283 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c486

def x487 : List ℕ := x486.tail
def y487 : List ℕ := 283 :: y486
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c487 : searchAt [] 3 x487 y487 151 = true := by
  decide +kernel
theorem d487 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x487 y487 151 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c487

def x488 : List ℕ := x487.tail
def y488 : List ℕ := 151 :: y486.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c488 : searchAt [] 5 x488 y488 137 = true := by
  decide +kernel
theorem d488 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x488 y488 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c488

def x489 : List ℕ := x488.tail
def y489 : List ℕ := 137 :: y488.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c489 : searchAt [] 9 x489 y489 71 = true := by
  decide +kernel
theorem d489 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x489 y489 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c489

def x490 : List ℕ := [151, 137, 127] ++ x489.tail
def y490 : List ℕ := [191, 113, 107, 71] ++ y488.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c490 : searchAt [] 4 x490 y490 151 = true := by
  decide +kernel
theorem d490 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x490 y490 151 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c490

def x491 : List ℕ := x490.tail
def y491 : List ℕ := 151 :: y490.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c491 : searchAt [] 6 x491 y491 137 = true := by
  decide +kernel
theorem d491 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x491 y491 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c491

def x492 : List ℕ := x491.tail
def y492 : List ℕ := 137 :: y490.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c492 : searchAt [] 8 x492 y492 127 = true := by
  decide +kernel
theorem d492 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x492 y492 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c492

def x493 : List ℕ := x489.tail
def y493 : List ℕ := 127 :: y490.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c493 : searchAt [] 8 x493 y493 121 = true := by
  decide +kernel
theorem d493 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x493 y493 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c493

def x494 : List ℕ := x493
def y494 : List ℕ := y490.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c494 : searchAt [(x490, y490, 151), (x491, y491, 137), (x492, y492, 127), (x493, y493, 121)] 12 x494 y494 61 = true := by
  decide +kernel
theorem d494 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x494 y494 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d490 C
    · exact d491 C
    · exact d492 C
    · exact d493 C
    ) _ _ _ _ (by norm_num) c494

def x495 : List ℕ := 137 :: x485.tail
def y495 : List ℕ := [227, 191, 151, 127, 113, 107, 71, 61] ++ y494.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c495 : searchAt [] 3 x495 y495 137 = true := by
  decide +kernel
theorem d495 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x495 y495 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c495

def x496 : List ℕ := x485.tail
def y496 : List ℕ := 137 :: y495.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c496 : searchAt [] 6 x496 y496 93 = true := by
  decide +kernel
theorem d496 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x496 y496 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c496

def x497 : List ℕ := x496
def y497 : List ℕ := y496.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c497 : searchAt [(x495, y495, 137), (x496, y496, 93)] 11 x497 y497 93 = true := by
  decide +kernel
theorem d497 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x497 y497 93 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d495 C
    · exact d496 C
    ) _ _ _ _ (by norm_num) c497

def x498 : List ℕ := x496
def y498 : List ℕ := y497.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c498 : searchAt [(x497, y497, 93)] 14 x498 y498 47 = true := by
  decide +kernel
theorem d498 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x498 y498 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d497 C
    ) _ _ _ _ (by norm_num) c498

def x499 : List ℕ := x496
def y499 : List ℕ := y494.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c499 : searchAt [(x486, y486, 283), (x487, y487, 151), (x488, y488, 137), (x489, y489, 71), (x494, y494, 61), (x498, y498, 47)] 15 x499 y499 47 = true := by
  decide +kernel
theorem d499 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x499 y499 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d486 C
    · exact d487 C
    · exact d488 C
    · exact d489 C
    · exact d494 C
    · exact d498 C
    ) _ _ _ _ (by norm_num) c499

def x500 : List ℕ := [61, 53, 31, 23, 19, 5]
def y500 : List ℕ := [127, 113, 107, 71, 47] ++ y485.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c500 : searchAt [] 8 x500 y500 121 = true := by
  decide +kernel
theorem d500 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x500 y500 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c500

def x501 : List ℕ := x500.tail
def y501 : List ℕ := 61 :: y500.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c501 : searchAt [] 13 x501 y501 53 = true := by
  decide +kernel
theorem d501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x501 y501 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c501

def x502 : List ℕ := [71, 61, 31, 23, 19, 5]
def y502 : List ℕ := [227, 191, 151, 137, 127, 113, 107, 53] ++ y501.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c502 : searchAt [] 2 x502 y502 281 = true := by
  decide +kernel
theorem d502 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x502 y502 281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c502

def x503 : List ℕ := x502.tail
def y503 : List ℕ := [71, 53] ++ y501.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c503 : searchAt [] 11 x503 y503 61 = true := by
  decide +kernel
theorem d503 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x503 y503 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c503

def x504 : List ℕ := [191, 137, 127, 31, 23, 19, 5]
def y504 : List ℕ := [151, 113, 107, 71, 61] ++ y503.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c504 : searchAt [] 2 x504 y504 191 = true := by
  decide +kernel
theorem d504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x504 y504 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c504

def x505 : List ℕ := x504.tail
def y505 : List ℕ := 191 :: y504
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c505 : searchAt [] 4 x505 y505 137 = true := by
  decide +kernel
theorem d505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x505 y505 137 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c505

def x506 : List ℕ := x505.tail
def y506 : List ℕ := 137 :: y504.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c506 : searchAt [] 6 x506 y506 127 = true := by
  decide +kernel
theorem d506 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x506 y506 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c506

def x507 : List ℕ := x477.tail
def y507 : List ℕ := 127 :: y504.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c507 : searchAt [] 7 x507 y507 121 = true := by
  decide +kernel
theorem d507 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x507 y507 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c507

def x508 : List ℕ := x507
def y508 : List ℕ := y504.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c508 : searchAt [(x504, y504, 191), (x505, y505, 137), (x506, y506, 127), (x507, y507, 121)] 11 x508 y508 61 = true := by
  decide +kernel
theorem d508 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x508 y508 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d504 C
    · exact d505 C
    · exact d506 C
    · exact d507 C
    ) _ _ _ _ (by norm_num) c508

def x509 : List ℕ := x507
def y509 : List ℕ := y503.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c509 : searchAt [(x502, y502, 281), (x503, y503, 61), (x508, y508, 61)] 14 x509 y509 31 = true := by
  decide +kernel
theorem d509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x509 y509 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d502 C
    · exact d503 C
    · exact d508 C
    ) _ _ _ _ (by norm_num) c509

def x510 : List ℕ := x507
def y510 : List ℕ := y501.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c510 : searchAt [(x500, y500, 121), (x501, y501, 53), (x509, y509, 31)] 15 x510 y510 31 = true := by
  decide +kernel
theorem d510 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x510 y510 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d500 C
    · exact d501 C
    · exact d509 C
    ) _ _ _ _ (by norm_num) c510

def x511 : List ℕ := x507
def y511 : List ℕ := y485.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c511 : searchAt [(x481, y481, 191), (x482, y482, 151), (x483, y483, 127), (x484, y484, 121), (x485, y485, 53), (x499, y499, 47), (x510, y510, 31)] 17 x511 y511 31 = true := by
  decide +kernel
theorem d511 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x511 y511 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d481 C
    · exact d482 C
    · exact d483 C
    · exact d484 C
    · exact d485 C
    · exact d499 C
    · exact d510 C
    ) _ _ _ _ (by norm_num) c511

def x512 : List ℕ := [191, 127, 107, 73, 47, 37, 23, 19, 5]
def y512 : List ℕ := [137, 71, 53, 31] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c512 : searchAt [] 2 x512 y512 191 = true := by
  decide +kernel
theorem d512 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x512 y512 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c512

def x513 : List ℕ := x512.tail
def y513 : List ℕ := 191 :: y512
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c513 : searchAt [] 3 x513 y513 127 = true := by
  decide +kernel
theorem d513 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x513 y513 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c513

def x514 : List ℕ := x513.tail
def y514 : List ℕ := 127 :: y512.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c514 : searchAt [] 5 x514 y514 107 = true := by
  decide +kernel
theorem d514 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x514 y514 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c514

def x515 : List ℕ := x514.tail
def y515 : List ℕ := 107 :: y512.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c515 : searchAt [] 8 x515 y515 73 = true := by
  decide +kernel
theorem d515 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x515 y515 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c515

def x516 : List ℕ := x515.tail
def y516 : List ℕ := 73 :: y512.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c516 : searchAt [] 8 x516 y516 47 = true := by
  decide +kernel
theorem d516 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x516 y516 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c516

def x517 : List ℕ := [137, 127, 73, 37, 23, 19, 5]
def y517 : List ℕ := [191, 107, 71, 53, 47] ++ y512.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c517 : searchAt [] 2 x517 y517 273 = true := by
  decide +kernel
theorem d517 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x517 y517 273 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c517

def x518 : List ℕ := x517.tail
def y518 : List ℕ := 137 :: y517.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c518 : searchAt [] 4 x518 y518 127 = true := by
  decide +kernel
theorem d518 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x518 y518 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c518

def x519 : List ℕ := x518.tail
def y519 : List ℕ := 127 :: y517.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c519 : searchAt [] 4 x519 y519 73 = true := by
  decide +kernel
theorem d519 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x519 y519 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c519

def x520 : List ℕ := x516.tail
def y520 : List ℕ := 73 :: y517.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c520 : searchAt [] 7 x520 y520 73 = true := by
  decide +kernel
theorem d520 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x520 y520 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c520

def x521 : List ℕ := x520
def y521 : List ℕ := y517.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c521 : searchAt [(x517, y517, 273), (x518, y518, 127), (x519, y519, 73), (x520, y520, 73)] 12 x521 y521 37 = true := by
  decide +kernel
theorem d521 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x521 y521 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d517 C
    · exact d518 C
    · exact d519 C
    · exact d520 C
    ) _ _ _ _ (by norm_num) c521

def x522 : List ℕ := [23, 19, 5]
def y522 : List ℕ := 37 :: y521.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c522 : searchAt [] 15 x522 y522 23 = true := by
  decide +kernel
theorem d522 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x522 y522 23 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c522

def x523 : List ℕ := x522
def y523 : List ℕ := y521.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c523 : searchAt [(x512, y512, 191), (x513, y513, 127), (x514, y514, 107), (x515, y515, 73), (x516, y516, 47), (x521, y521, 37), (x522, y522, 23)] 15 x523 y523 23 = true := by
  decide +kernel
theorem d523 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x523 y523 23 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d512 C
    · exact d513 C
    · exact d514 C
    · exact d515 C
    · exact d516 C
    · exact d521 C
    · exact d522 C
    ) _ _ _ _ (by norm_num) c523

def x524 : List ℕ := [127, 73, 71, 53, 47, 37, 31, 19, 5]
def y524 : List ℕ := [61, 23] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c524 : searchAt [] 5 x524 y524 127 = true := by
  decide +kernel
theorem d524 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x524 y524 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c524

def x525 : List ℕ := x524.tail
def y525 : List ℕ := 127 :: y524
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c525 : searchAt [] 3 x525 y525 73 = true := by
  decide +kernel
theorem d525 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x525 y525 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c525

def x526 : List ℕ := x525.tail
def y526 : List ℕ := 73 :: y524
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c526 : searchAt [] 6 x526 y526 71 = true := by
  decide +kernel
theorem d526 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x526 y526 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c526

def x527 : List ℕ := x526.tail
def y527 : List ℕ := 71 :: y524
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c527 : searchAt [] 9 x527 y527 53 = true := by
  decide +kernel
theorem d527 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x527 y527 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c527

def x528 : List ℕ := [191, 127, 73, 71] ++ x527.tail
def y528 : List ℕ := [107, 61, 53] ++ y524.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c528 : searchAt [] 2 x528 y528 191 = true := by
  decide +kernel
theorem d528 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x528 y528 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c528

def x529 : List ℕ := x528.tail
def y529 : List ℕ := 191 :: y528
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c529 : searchAt [] 3 x529 y529 127 = true := by
  decide +kernel
theorem d529 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x529 y529 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c529

def x530 : List ℕ := x529.tail
def y530 : List ℕ := 127 :: y528
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c530 : searchAt [] 7 x530 y530 73 = true := by
  decide +kernel
theorem d530 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x530 y530 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c530

def x531 : List ℕ := x530.tail
def y531 : List ℕ := 73 :: y528.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c531 : searchAt [] 6 x531 y531 71 = true := by
  decide +kernel
theorem d531 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x531 y531 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c531

def x532 : List ℕ := x527.tail
def y532 : List ℕ := 71 :: y528.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c532 : searchAt [] 9 x532 y532 47 = true := by
  decide +kernel
theorem d532 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x532 y532 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c532

def x533 : List ℕ := x532
def y533 : List ℕ := y528.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c533 : searchAt [(x528, y528, 191), (x529, y529, 127), (x530, y530, 73), (x531, y531, 71), (x532, y532, 47)] 12 x533 y533 47 = true := by
  decide +kernel
theorem d533 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x533 y533 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d528 C
    · exact d529 C
    · exact d530 C
    · exact d531 C
    · exact d532 C
    ) _ _ _ _ (by norm_num) c533

def x534 : List ℕ := [107, 73, 71, 61, 37, 31, 19, 5]
def y534 : List ℕ := [191, 127, 53, 47] ++ y524.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c534 : searchAt [] 2 x534 y534 213 = true := by
  decide +kernel
theorem d534 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x534 y534 213 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c534

def x535 : List ℕ := x534.tail
def y535 : List ℕ := 107 :: y534.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c535 : searchAt [] 7 x535 y535 73 = true := by
  decide +kernel
theorem d535 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x535 y535 73 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c535

def x536 : List ℕ := x535.tail
def y536 : List ℕ := 73 :: y535.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c536 : searchAt [] 6 x536 y536 71 = true := by
  decide +kernel
theorem d536 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x536 y536 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c536

def x537 : List ℕ := x536.tail
def y537 : List ℕ := 71 :: y535.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c537 : searchAt [] 8 x537 y537 61 = true := by
  decide +kernel
theorem d537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x537 y537 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c537

def x538 : List ℕ := x532.tail
def y538 : List ℕ := 61 :: y535.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c538 : searchAt [] 9 x538 y538 37 = true := by
  decide +kernel
theorem d538 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x538 y538 37 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c538

def x539 : List ℕ := x538
def y539 : List ℕ := y534.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c539 : searchAt [(x534, y534, 213), (x535, y535, 73), (x536, y536, 71), (x537, y537, 61), (x538, y538, 37)] 12 x539 y539 37 = true := by
  decide +kernel
theorem d539 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x539 y539 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d534 C
    · exact d535 C
    · exact d536 C
    · exact d537 C
    · exact d538 C
    ) _ _ _ _ (by norm_num) c539

def x540 : List ℕ := [191, 107, 61, 47, 31, 19, 5]
def y540 : List ℕ := [151, 127, 113, 71, 53, 37] ++ y524.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c540 : searchAt [] 2 x540 y540 191 = true := by
  decide +kernel
theorem d540 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x540 y540 191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c540

def x541 : List ℕ := x540.tail
def y541 : List ℕ := 191 :: y540
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c541 : searchAt [] 3 x541 y541 107 = true := by
  decide +kernel
theorem d541 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x541 y541 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c541

def x542 : List ℕ := x541.tail
def y542 : List ℕ := 107 :: y540.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c542 : searchAt [] 9 x542 y542 61 = true := by
  decide +kernel
theorem d542 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x542 y542 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c542

def x543 : List ℕ := x542.tail
def y543 : List ℕ := 61 :: y540.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c543 : searchAt [] 11 x543 y543 47 = true := by
  decide +kernel
theorem d543 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x543 y543 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c543

def x544 : List ℕ := [31, 19, 5]
def y544 : List ℕ := 47 :: y542.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c544 : searchAt [] 13 x544 y544 31 = true := by
  decide +kernel
theorem d544 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x544 y544 31 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c544

def x545 : List ℕ := x544
def y545 : List ℕ := y544.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c545 : searchAt [(x540, y540, 191), (x541, y541, 107), (x542, y542, 61), (x543, y543, 47), (x544, y544, 31)] 14 x545 y545 31 = true := by
  decide +kernel
theorem d545 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x545 y545 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d540 C
    · exact d541 C
    · exact d542 C
    · exact d543 C
    · exact d544 C
    ) _ _ _ _ (by norm_num) c545

def x546 : List ℕ := [113, 71, 47, 19, 5]
def y546 : List ℕ := [107, 53, 37, 31] ++ y524.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c546 : searchAt [] 2 x546 y546 113 = true := by
  decide +kernel
theorem d546 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x546 y546 113 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c546

def x547 : List ℕ := x546.tail
def y547 : List ℕ := 113 :: y546
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c547 : searchAt [] 4 x547 y547 71 = true := by
  decide +kernel
theorem d547 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x547 y547 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c547

def x548 : List ℕ := [47, 19, 5]
def y548 : List ℕ := 71 :: y546.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c548 : searchAt [] 3 x548 y548 47 = true := by
  decide +kernel
theorem d548 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x548 y548 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c548

def x549 : List ℕ := [19, 5]
def y549 : List ℕ := 47 :: y546.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c549 : searchAt [] 9 x549 y549 37 = true := by
  decide +kernel
theorem d549 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x549 y549 37 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c549

def x550 : List ℕ := x549
def y550 : List ℕ := y546.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c550 : searchAt [(x546, y546, 113), (x547, y547, 71), (x548, y548, 47), (x549, y549, 37)] 12 x550 y550 19 = true := by
  decide +kernel
theorem d550 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x550 y550 19 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d546 C
    · exact d547 C
    · exact d548 C
    · exact d549 C
    ) _ _ _ _ (by norm_num) c550

def x551 : List ℕ := x549
def y551 : List ℕ := y524.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c551 : searchAt [(x524, y524, 127), (x525, y525, 73), (x526, y526, 71), (x527, y527, 53), (x533, y533, 47), (x539, y539, 37), (x545, y545, 31), (x550, y550, 19)] 16 x551 y551 19 = true := by
  decide +kernel
theorem d551 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x551 y551 19 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d524 C
    · exact d525 C
    · exact d526 C
    · exact d527 C
    · exact d533 C
    · exact d539 C
    · exact d545 C
    · exact d550 C
    ) _ _ _ _ (by norm_num) c551

def x552 : List ℕ := [137, 127, 71, 47, 31, 29, 23, 5]
def y552 : List ℕ := [191, 173, 61, 53, 19] ++ y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c552 : searchAt [] 2 x552 y552 273 = true := by
  decide +kernel
theorem d552 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x552 y552 273 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c552

def x553 : List ℕ := x552.tail
def y553 : List ℕ := 137 :: y552.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c553 : searchAt [] 5 x553 y553 127 = true := by
  decide +kernel
theorem d553 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x553 y553 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c553

def x554 : List ℕ := x553.tail
def y554 : List ℕ := 127 :: y553.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c554 : searchAt [] 4 x554 y554 71 = true := by
  decide +kernel
theorem d554 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x554 y554 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c554

def x555 : List ℕ := x554.tail
def y555 : List ℕ := 71 :: y553.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c555 : searchAt [] 9 x555 y555 47 = true := by
  decide +kernel
theorem d555 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x555 y555 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c555

def x556 : List ℕ := x555.tail
def y556 : List ℕ := 47 :: y552.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c556 : searchAt [] 13 x556 y556 31 = true := by
  decide +kernel
theorem d556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x556 y556 31 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c556

def x557 : List ℕ := [29, 23, 5]
def y557 : List ℕ := 31 :: y556.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c557 : searchAt [] 11 x557 y557 29 = true := by
  decide +kernel
theorem d557 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x557 y557 29 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c557

def x558 : List ℕ := [137, 127, 61, 59, 47, 31, 23, 5]
def y558 : List ℕ := [191, 107, 71, 53, 29] ++ y556.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c558 : searchAt [] 2 x558 y558 273 = true := by
  decide +kernel
theorem d558 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x558 y558 273 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c558

def x559 : List ℕ := x558.tail
def y559 : List ℕ := 137 :: y558.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c559 : searchAt [] 4 x559 y559 127 = true := by
  decide +kernel
theorem d559 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x559 y559 127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c559

def x560 : List ℕ := x559.tail
def y560 : List ℕ := 127 :: y558.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c560 : searchAt [] 5 x560 y560 121 = true := by
  decide +kernel
theorem d560 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x560 y560 121 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c560

def x561 : List ℕ := x560.tail
def y561 : List ℕ := 61 :: y558.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c561 : searchAt [] 7 x561 y561 59 = true := by
  decide +kernel
theorem d561 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x561 y561 59 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c561

def x562 : List ℕ := [107, 61, 47, 31, 23, 5]
def y562 : List ℕ := [137, 127, 89, 79, 71, 59] ++ y561.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c562 : searchAt [] 5 x562 y562 107 = true := by
  decide +kernel
theorem d562 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x562 y562 107 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c562

def x563 : List ℕ := x562.tail
def y563 : List ℕ := 107 :: y562.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c563 : searchAt [] 10 x563 y563 61 = true := by
  decide +kernel
theorem d563 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x563 y563 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c563

def x564 : List ℕ := x561.tail
def y564 : List ℕ := 61 :: y563.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c564 : searchAt [] 14 x564 y564 47 = true := by
  decide +kernel
theorem d564 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x564 y564 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c564

def x565 : List ℕ := x564
def y565 : List ℕ := y564.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c565 : searchAt [(x562, y562, 107), (x563, y563, 61), (x564, y564, 47)] 14 x565 y565 47 = true := by
  decide +kernel
theorem d565 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x565 y565 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d562 C
    · exact d563 C
    · exact d564 C
    ) _ _ _ _ (by norm_num) c565

def x566 : List ℕ := [79, 71, 61, 31, 23, 5]
def y566 : List ℕ := [137, 127, 107, 59, 53, 47] ++ y558.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c566 : searchAt [] 2 x566 y566 157 = true := by
  decide +kernel
theorem d566 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x566 y566 157 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c566

def x567 : List ℕ := x566.tail
def y567 : List ℕ := 79 :: y566.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c567 : searchAt [] 7 x567 y567 71 = true := by
  decide +kernel
theorem d567 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x567 y567 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c567

def x568 : List ℕ := x567.tail
def y568 : List ℕ := 71 :: y567.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c568 : searchAt [] 9 x568 y568 61 = true := by
  decide +kernel
theorem d568 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x568 y568 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c568

def x569 : List ℕ := [31, 23, 5]
def y569 : List ℕ := 61 :: y567.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c569 : searchAt [] 9 x569 y569 61 = true := by
  decide +kernel
theorem d569 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x569 y569 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c569

def x570 : List ℕ := x569
def y570 : List ℕ := y567.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c570 : searchAt [(x566, y566, 157), (x567, y567, 71), (x568, y568, 61), (x569, y569, 61)] 14 x570 y570 31 = true := by
  decide +kernel
theorem d570 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x570 y570 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d566 C
    · exact d567 C
    · exact d568 C
    · exact d569 C
    ) _ _ _ _ (by norm_num) c570

def x571 : List ℕ := [79, 23, 5]
def y571 : List ℕ := [107, 71, 59, 53, 47, 31] ++ y570.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c571 : searchAt [] 5 x571 y571 79 = true := by
  decide +kernel
theorem d571 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x571 y571 79 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c571

def x572 : List ℕ := [23, 5]
def y572 : List ℕ := 79 :: y571.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c572 : searchAt [] 3 x572 y572 45 = true := by
  decide +kernel
theorem d572 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x572 y572 45 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c572

def x573 : List ℕ := x572
def y573 : List ℕ := 31 :: y570.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c573 : searchAt [(x571, y571, 79), (x572, y572, 45)] 13 x573 y573 23 = true := by
  decide +kernel
theorem d573 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x573 y573 23 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d571 C
    · exact d572 C
    ) _ _ _ _ (by norm_num) c573

def x574 : List ℕ := x572
def y574 : List ℕ := y570.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c574 : searchAt [(x558, y558, 273), (x559, y559, 127), (x560, y560, 121), (x561, y561, 59), (x565, y565, 47), (x570, y570, 31), (x573, y573, 23)] 15 x574 y574 23 = true := by
  decide +kernel
theorem d574 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x574 y574 23 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d558 C
    · exact d559 C
    · exact d560 C
    · exact d561 C
    · exact d565 C
    · exact d570 C
    · exact d573 C
    ) _ _ _ _ (by norm_num) c574

def x575 : List ℕ := [59, 53, 47, 31, 5]
def y575 : List ℕ := [29, 23] ++ y556.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c575 : searchAt [] 6 x575 y575 59 = true := by
  decide +kernel
theorem d575 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x575 y575 59 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c575

def x576 : List ℕ := x575.tail
def y576 : List ℕ := 59 :: y575
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c576 : searchAt [] 8 x576 y576 53 = true := by
  decide +kernel
theorem d576 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x576 y576 53 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c576

def x577 : List ℕ := [47, 31, 5]
def y577 : List ℕ := 53 :: y575
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c577 : searchAt [] 12 x577 y577 47 = true := by
  decide +kernel
theorem d577 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x577 y577 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c577

def x578 : List ℕ := [71, 31, 5]
def y578 : List ℕ := [61, 59, 53, 47] ++ y575
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c578 : searchAt [] 7 x578 y578 71 = true := by
  decide +kernel
theorem d578 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x578 y578 71 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c578

def x579 : List ℕ := [31, 5]
def y579 : List ℕ := 71 :: y578
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c579 : searchAt [] 6 x579 y579 61 = true := by
  decide +kernel
theorem d579 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x579 y579 61 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c579

def x580 : List ℕ := x579
def y580 : List ℕ := 47 :: y575
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c580 : searchAt [(x578, y578, 71), (x579, y579, 61)] 12 x580 y580 31 = true := by
  decide +kernel
theorem d580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x580 y580 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d578 C
    · exact d579 C
    ) _ _ _ _ (by norm_num) c580

def x581 : List ℕ := [5]
def y581 : List ℕ := 31 :: y575
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c581 : searchAt [] 13 x581 y581 17 = true := by
  decide +kernel
theorem d581 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x581 y581 17 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c581

def x582 : List ℕ := [5]
def y582 : List ℕ := y575.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c582 : searchAt [(x575, y575, 59), (x576, y576, 53), (x577, y577, 47), (x580, y580, 31), (x581, y581, 17)] 13 x582 y582 17 = true := by
  decide +kernel
theorem d582 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x582 y582 17 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d575 C
    · exact d576 C
    · exact d577 C
    · exact d580 C
    · exact d581 C
    ) _ _ _ _ (by norm_num) c582

def x583 : List ℕ := [5]
def y583 : List ℕ := y556.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c583 : searchAt [(x552, y552, 273), (x553, y553, 127), (x554, y554, 71), (x555, y555, 47), (x556, y556, 31), (x557, y557, 29), (x574, y574, 23), (x582, y582, 17)] 16 x583 y583 17 = true := by
  decide +kernel
theorem d583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x583 y583 17 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d552 C
    · exact d553 C
    · exact d554 C
    · exact d555 C
    · exact d556 C
    · exact d557 C
    · exact d574 C
    · exact d582 C
    ) _ _ _ _ (by norm_num) c583

def x584 : List ℕ := [5]
def y584 : List ℕ := y409.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c584 : searchAt [(x409, y409, 73), (x410, y410, 71), (x420, y420, 61), (x424, y424, 53), (x453, y453, 47), (x480, y480, 37), (x511, y511, 31), (x523, y523, 23), (x551, y551, 19), (x583, y583, 17)] 21 x584 y584 9 = true := by
  decide +kernel
theorem d584 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x584 y584 9 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d409 C
    · exact d410 C
    · exact d420 C
    · exact d424 C
    · exact d453 C
    · exact d480 C
    · exact d511 C
    · exact d523 C
    · exact d551 C
    · exact d583 C
    ) _ _ _ _ (by norm_num) c584

def x585 : List ℕ := [47, 31, 23, 11]
def y585 : List ℕ := [71, 61, 53, 43, 5] ++ y6.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c585 : searchAt [] 3 x585 y585 47 = true := by
  decide +kernel
theorem d585 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x585 y585 47 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c585

def x586 : List ℕ := x585.tail
def y586 : List ℕ := 47 :: y585.drop 3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c586 : searchAt [] 11 x586 y586 31 = true := by
  decide +kernel
theorem d586 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x586 y586 31 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c586

def x587 : List ℕ := [23, 11]
def y587 : List ℕ := 31 :: y585.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c587 : searchAt [] 8 x587 y587 23 = true := by
  decide +kernel
theorem d587 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x587 y587 23 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c587

def x588 : List ℕ := [47, 11]
def y588 : List ℕ := [71, 53, 43, 31, 23] ++ y587.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c588 : searchAt [] 2 x588 y588 93 = true := by
  decide +kernel
theorem d588 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x588 y588 93 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c588

def x589 : List ℕ := [11]
def y589 : List ℕ := 47 :: y588.drop 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c589 : searchAt [] 5 x589 y589 41 = true := by
  decide +kernel
theorem d589 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x589 y589 41 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c589

def x590 : List ℕ := [11]
def y590 : List ℕ := y588.drop 4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c590 : searchAt [(x588, y588, 93), (x589, y589, 41)] 11 x590 y590 21 = true := by
  decide +kernel
theorem d590 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x590 y590 21 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d588 C
    · exact d589 C
    ) _ _ _ _ (by norm_num) c590

def x591 : List ℕ := []
def y591 : List ℕ := 11 :: y587.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c591 : searchAt [] 11 x591 y591 9 = true := by
  decide +kernel
theorem d591 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x591 y591 9 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c591

def x592 : List ℕ := []
def y592 : List ℕ := y587.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c592 : searchAt [(x585, y585, 47), (x586, y586, 31), (x587, y587, 23), (x590, y590, 21), (x591, y591, 9)] 17 x592 y592 5 = true := by
  decide +kernel
theorem d592 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x592 y592 5 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d585 C
    · exact d586 C
    · exact d587 C
    · exact d590 C
    · exact d591 C
    ) _ _ _ _ (by norm_num) c592

def x593 : List ℕ := []
def y593 : List ℕ := [2, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c593 : searchAt [(x0, y0, 281), (x10, y10, 53), (x26, y26, 47), (x39, y39, 43), (x62, y62, 37), (x96, y96, 37), (x408, y408, 11), (x584, y584, 9), (x592, y592, 5)] 24 x593 y593 3 = true := by
  decide +kernel
theorem d593 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x593 y593 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d0 C
    · exact d10 C
    · exact d26 C
    · exact d39 C
    · exact d62 C
    · exact d96 C
    · exact d408 C
    · exact d584 C
    · exact d592 C
    ) _ _ _ _ (by norm_num) c593

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H1 := by
  classical
  intro a P ha hp E hbudget
  change good P
  by_contra hbad
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p h => ⟨(hp p h).1, (hp p h).2.1⟩
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP
    (prime_dvd_prime_pow (z := 3) (e := 8) Nat.prime_three) E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  have hf (p : ℕ) (h : p ∈ ({3,7,17,67,83,331,661} : Finset ℕ)) : p ∉ P :=
    fun hp' => (hp p hp').2.2 h
  have h7 : ∀ p ∈ P, ¬ 7 ∣ p + 1 :=
    fun p h d => hf 7 (by decide) (S1 7 (by decide) (by decide) (by decide) p h d)
  have hprod : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hled : ¬ 3 ^ 9 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hprod).mp hd
    rw [Nat.factorization_prod_apply (fun p _ => by omega)] at hval
    omega
  let C : Ctx P a :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hcz p h hd => S1 c hc hc2 (hn3 hcz) p h hd
      s3 := fun c hc hc2 hcz p h p' h' hd hd' => S3 c hc hc2 (hn3 hcz) p h p' h' hd hd'
      s6 := fun c hc hc2 hcz p h => S6 c hc hc2 (hn3 hcz) p h
      hc7 := h7
      led := hled
      hm := ha
      bad := hbad }
  refine d593 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p h hsmall => ?_⟩
  · simp [x593] at hx
  · simp only [y593, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h => (hP 2 h).2 rfl
    all_goals exact hf _ (by decide)
  · have hprime := (hP p h).1
    have hne2 := (hP p h).2
    interval_cases p <;> first | exact absurd rfl hne2 | exact absurd hprime (by norm_num)

end OMA.P_Erdos1052_z3_e11_stripped_sieve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_z3_e11_stripped_sieve.step_proof
