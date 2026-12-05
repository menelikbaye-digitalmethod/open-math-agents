import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1.H1.R1.H1.

/-! Frontier soundness adapted from @aroth01, PR 42264 (Apache-2.0). New certificate: 124681 states, 193 pieces, with 23, 367, 31 and 61 forced. -/
namespace OMA.P_Erdos1052_z3_e5_odd_part2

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
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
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
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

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
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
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
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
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
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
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
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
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
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).
def x1003 : List ℕ := [9343, 8191, 257, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y1003 : List ℕ := [7591, 4111, 1663, 733, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c1003 : search [] 1024 x1003 y1003 9343 (opens x1003) (succProd x1003) x1003.prod (cands x1003 9343) = true := by
  decide +kernel

theorem d1003 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1003 y1003 9343 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c1003

def x1668 : List ℕ := [11743, 8191, 257, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y1668 : List ℕ := [9343, 7591, 4111, 1663, 733, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c1668 : search [] 1024 x1668 y1668 11743 (opens x1668) (succProd x1668) x1668.prod (cands x1668 11743) = true := by
  decide +kernel

theorem d1668 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1668 y1668 11743 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c1668

def x544 : List ℕ := [257, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y544 : List ℕ := [4111, 1663, 733, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c544 : search [(x1003, y1003, 9343), (x1668, y1668, 11743)] 1024 x544 y544 4097 (opens x544) (succProd x544) x544.prod (cands x544 4097) = true := by
  decide +kernel

theorem d544 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x544 y544 4097 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d1003 C | exact d1668 C) _ _ _ _ (by norm_num) c544

def x24 : List ℕ := [257, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y24 : List ℕ := [733, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c24 : search [(x544, y544, 4097)] 1024 x24 y24 1025 (opens x24) (succProd x24) x24.prod (cands x24 1025) = true := by
  decide +kernel

theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 1025 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d544 C) _ _ _ _ (by norm_num) c24

def x2615 : List ℕ := [131071, 12553, 6277, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y2615 : List ℕ := [98047, 76231, 8191, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c2615 : search [] 1024 x2615 y2615 524281 (opens x2615) (succProd x2615) x2615.prod (cands x2615 524281) = true := by
  decide +kernel

theorem d2615 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2615 y2615 524281 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c2615

def x3597 : List ℕ := [76231, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y3597 : List ℕ := [131071, 98047, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c3597 : search [] 1024 x3597 y3597 152461 (opens x3597) (succProd x3597) x3597.prod (cands x3597 152461) = true := by
  decide +kernel

theorem d3597 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3597 y3597 152461 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c3597

def x4768 : List ℕ := [16777183, 4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y4768 : List ℕ := [219149407, 205695487, 134912671, 109051903, 73269247, 33554167, 12855967, 10196887, 4579327, 1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c4768 : search [] 1024 x4768 y4768 268434913 (opens x4768) (succProd x4768) x4768.prod (cands x4768 268434913) = true := by
  decide +kernel

theorem d4768 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4768 y4768 268434913 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c4768

def x4580 : List ℕ := [4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y4580 : List ℕ := [12855967, 10196887, 4579327, 1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c4580 : search [(x4768, y4768, 268434913)] 1024 x4580 y4580 16777081 (opens x4580) (succProd x4580) x4580.prod (cands x4580 16777081) = true := by
  decide +kernel

theorem d4580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4580 y4580 16777081 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d4768 C) _ _ _ _ (by norm_num) c4580

def x4565 : List ℕ := [524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y4565 : List ℕ := [1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c4565 : search [(x4580, y4580, 16777081)] 1024 x4565 y4565 524287 (opens x4565) (succProd x4565) x4565.prod (cands x4565 524287) = true := by
  decide +kernel

theorem d4565 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4565 y4565 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d4580 C) _ _ _ _ (by norm_num) c4565

def x4202 : List ℕ := [131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y4202 : List ℕ := [262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c4202 : search [(x4565, y4565, 524287)] 1024 x4202 y4202 524281 (opens x4202) (succProd x4202) x4202.prod (cands x4202 524281) = true := by
  decide +kernel

theorem d4202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4202 y4202 524281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d4565 C) _ _ _ _ (by norm_num) c4202

def x7256 : List ℕ := [131071, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y7256 : List ℕ := [252151, 98047, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c7256 : search [] 1024 x7256 y7256 131071 (opens x7256) (succProd x7256) x7256.prod (cands x7256 131071) = true := by
  decide +kernel

theorem d7256 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7256 y7256 131071 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c7256

def x6973 : List ℕ := [9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y6973 : List ℕ := [98047, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c6973 : search [(x7256, y7256, 131071)] 1024 x6973 y6973 74737 (opens x6973) (succProd x6973) x6973.prod (cands x6973 74737) = true := by
  decide +kernel

theorem d6973 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6973 y6973 74737 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d7256 C) _ _ _ _ (by norm_num) c6973

def x3415 : List ℕ := [9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y3415 : List ℕ := [71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c3415 : search [(x3597, y3597, 152461), (x4202, y4202, 524281), (x6973, y6973, 74737)] 1024 x3415 y3415 74737 (opens x3415) (succProd x3415) x3415.prod (cands x3415 74737) = true := by
  decide +kernel

theorem d3415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3415 y3415 74737 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d3597 C | exact d4202 C | exact d6973 C) _ _ _ _ (by norm_num) c3415

def x8472 : List ℕ := [25100287, 131071, 50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y8472 : List ℕ := [27257983, 20393983, 13631383, 4194271, 1568767, 524287, 98047, 76231, 9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c8472 : search [] 1024 x8472 y8472 25100287 (opens x8472) (succProd x8472) x8472.prod (cands x8472 25100287) = true := by
  decide +kernel

theorem d8472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8472 y8472 25100287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c8472

def x8098 : List ℕ := [131071, 50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y8098 : List ℕ := [4194271, 1568767, 524287, 98047, 76231, 9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c8098 : search [(x8472, y8472, 25100287)] 1024 x8098 y8098 8388481 (opens x8098) (succProd x8098) x8098.prod (cands x8098 8388481) = true := by
  decide +kernel

theorem d8098 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8098 y8098 8388481 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d8472 C) _ _ _ _ (by norm_num) c8098

def x10060 : List ℕ := [16381, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y10060 : List ℕ := [25111, 9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c10060 : search [] 1024 x10060 y10060 16381 (opens x10060) (succProd x10060) x10060.prod (cands x10060 16381) = true := by
  decide +kernel

theorem d10060 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10060 y10060 16381 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c10060

def x8076 : List ℕ := [8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y8076 : List ℕ := [9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c8076 : search [(x8098, y8098, 8388481), (x10060, y10060, 16381)] 1024 x8076 y8076 16381 (opens x8076) (succProd x8076) x8076.prod (cands x8076 16381) = true := by
  decide +kernel

theorem d8076 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8076 y8076 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d8098 C | exact d10060 C) _ _ _ _ (by norm_num) c8076

def x11655 : List ℕ := [8191, 1663, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y11655 : List ℕ := [6277, 3061, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c11655 : search [] 1024 x11655 y11655 8191 (opens x11655) (succProd x11655) x11655.prod (cands x11655 8191) = true := by
  decide +kernel

theorem d11655 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11655 y11655 8191 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c11655

def x12411 : List ℕ := [12241, 11743, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y12411 : List ℕ := [24481, 16381, 12553, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c12411 : search [] 1024 x12411 y12411 97921 (opens x12411) (succProd x12411) x12411.prod (cands x12411 97921) = true := by
  decide +kernel

theorem d12411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12411 y12411 97921 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c12411

def x13522 : List ℕ := [152671, 131071, 97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y13522 : List ℕ := [38167, 24481, 16381, 11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c13522 : search [] 1024 x13522 y13522 152671 (opens x13522) (succProd x13522) x13522.prod (cands x13522 152671) = true := by
  decide +kernel

theorem d13522 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13522 y13522 152671 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c13522

def x13520 : List ℕ := [97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y13520 : List ℕ := [38167, 24481, 16381, 11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c13520 : search [(x13522, y13522, 152671)] 1024 x13520 y13520 97927 (opens x13520) (succProd x13520) x13520.prod (cands x13520 97927) = true := by
  decide +kernel

theorem d13520 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13520 y13520 97927 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d13522 C) _ _ _ _ (by norm_num) c13520

def x14598 : List ℕ := [131071, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y14598 : List ℕ := [97927, 38167, 24481, 16381, 11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c14598 : search [] 1024 x14598 y14598 131071 (opens x14598) (succProd x14598) x14598.prod (cands x14598 131071) = true := by
  decide +kernel

theorem d14598 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14598 y14598 131071 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c14598

def x13413 : List ℕ := [12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y13413 : List ℕ := [11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c13413 : search [(x13520, y13520, 97927), (x14598, y14598, 131071)] 1024 x13413 y13413 12241 (opens x13413) (succProd x13413) x13413.prod (cands x13413 12241) = true := by
  decide +kernel

theorem d13413 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13413 y13413 12241 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d13520 C | exact d14598 C) _ _ _ _ (by norm_num) c13413

def x12400 : List ℕ := [8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y12400 : List ℕ := [1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c12400 : search [(x12411, y12411, 97921), (x13413, y13413, 12241)] 1024 x12400 y12400 8191 (opens x12400) (succProd x12400) x12400.prod (cands x12400 8191) = true := by
  decide +kernel

theorem d12400 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12400 y12400 8191 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d12411 C | exact d13413 C) _ _ _ _ (by norm_num) c12400

def x16862 : List ℕ := [60727, 12241, 11743, 8191, 7591, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y16862 : List ℕ := [24481, 16381, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c16862 : search [] 1024 x16862 y16862 60727 (opens x16862) (succProd x16862) x16862.prod (cands x16862 60727) = true := by
  decide +kernel

theorem d16862 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16862 y16862 60727 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c16862

def x16484 : List ℕ := [11743, 8191, 7591, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y16484 : List ℕ := [6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c16484 : search [(x16862, y16862, 60727)] 1024 x16484 y16484 11743 (opens x16484) (succProd x16484) x16484.prod (cands x16484 11743) = true := by
  decide +kernel

theorem d16484 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16484 y16484 11743 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d16862 C) _ _ _ _ (by norm_num) c16484

def x18863 : List ℕ := [16777183, 16158367, 6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y18863 : List ℕ := [12855967, 4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c18863 : search [] 1024 x18863 y18863 16777183 (opens x18863) (succProd x18863) x18863.prod (cands x18863 16777183) = true := by
  decide +kernel

theorem d18863 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18863 y18863 16777183 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c18863

def x18861 : List ℕ := [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y18861 : List ℕ := [12855967, 4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c18861 : search [(x18863, y18863, 16777183)] 1024 x18861 y18861 12534733 (opens x18861) (succProd x18861) x18861.prod (cands x18861 12534733) = true := by
  decide +kernel

theorem d18861 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18861 y18861 12534733 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18863 C) _ _ _ _ (by norm_num) c18861

def x18476 : List ℕ := [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y18476 : List ℕ := [4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c18476 : search [(x18861, y18861, 12534733)] 1024 x18476 y18476 4194271 (opens x18476) (succProd x18476) x18476.prod (cands x18476 4194271) = true := by
  decide +kernel

theorem d18476 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18476 y18476 4194271 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18861 C) _ _ _ _ (by norm_num) c18476

def x18379 : List ℕ := [524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y18379 : List ℕ := [97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c18379 : search [(x18476, y18476, 4194271)] 1024 x18379 y18379 524287 (opens x18379) (succProd x18379) x18379.prod (cands x18379 524287) = true := by
  decide +kernel

theorem d18379 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18379 y18379 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18476 C) _ _ _ _ (by norm_num) c18379

def x18220 : List ℕ := [12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y18220 : List ℕ := [7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c18220 : search [(x18379, y18379, 524287)] 1024 x18220 y18220 12241 (opens x18220) (succProd x18220) x18220.prod (cands x18220 12241) = true := by
  decide +kernel

theorem d18220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18220 y18220 12241 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d18379 C) _ _ _ _ (by norm_num) c18220

def x21587 : List ℕ := [8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y21587 : List ℕ := [9343, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c21587 : search [] 1024 x21587 y21587 8191 (opens x21587) (succProd x21587) x21587.prod (cands x21587 8191) = true := by
  decide +kernel

theorem d21587 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21587 y21587 8191 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c21587

def x16481 : List ℕ := [6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y16481 : List ℕ := [6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c16481 : search [(x16484, y16484, 11743), (x18220, y18220, 12241), (x21587, y21587, 8191)] 1024 x16481 y16481 6121 (opens x16481) (succProd x16481) x16481.prod (cands x16481 6121) = true := by
  decide +kernel

theorem d16481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16481 y16481 6121 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d16484 C | exact d18220 C | exact d21587 C) _ _ _ _ (by norm_num) c16481

def x11277 : List ℕ := [1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y11277 : List ℕ := [1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c11277 : search [(x11655, y11655, 8191), (x12400, y12400, 8191), (x16481, y16481, 6121)] 1024 x11277 y11277 1531 (opens x11277) (succProd x11277) x11277.prod (cands x11277 1531) = true := by
  decide +kernel

theorem d11277 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11277 y11277 1531 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d11655 C | exact d12400 C | exact d16481 C) _ _ _ _ (by norm_num) c11277

def x2562 : List ℕ := [383, 73, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y2562 : List ℕ := [311, 257, 191, 127, 103, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c2562 : search [(x2615, y2615, 524281), (x3415, y3415, 74737), (x8076, y8076, 16381), (x11277, y11277, 1531)] 1024 x2562 y2562 383 (opens x2562) (succProd x2562) x2562.prod (cands x2562 383) = true := by
  decide +kernel

theorem d2562 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2562 y2562 383 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d2615 C | exact d3415 C | exact d8076 C | exact d11277 C) _ _ _ _ (by norm_num) c2562

def x23570 : List ℕ := [3181, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y23570 : List ℕ := [195071, 156971, 131071, 79103, 76343, 48767, 39551, 26161, 25447, 13183, 11743, 9887, 8807, 8191, 6361, 6143, 4943, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c23570 : search [] 1024 x23570 y23570 203521 (opens x23570) (succProd x23570) x23570.prod (cands x23570 203521) = true := by
  decide +kernel

theorem d23570 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23570 y23570 203521 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c23570

def x23050 : List ℕ := [3181, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y23050 : List ℕ := [13183, 11743, 9887, 8807, 8191, 6361, 6143, 4943, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c23050 : search [(x23570, y23570, 203521)] 1024 x23050 y23050 12721 (opens x23050) (succProd x23050) x23050.prod (cands x23050 12721) = true := by
  decide +kernel

theorem d23050 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23050 y23050 12721 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d23570 C) _ _ _ _ (by norm_num) c23050

def x24196 : List ℕ := [4127, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y24196 : List ℕ := [3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c24196 : search [] 1024 x24196 y24196 4127 (opens x24196) (succProd x24196) x24196.prod (cands x24196 4127) = true := by
  decide +kernel

theorem d24196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24196 y24196 4127 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c24196

def x25811 : List ℕ := [16777183, 1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y25811 : List ℕ := [32319487, 27591793, 25161727, 4811647, 4194271, 2096893, 2019967, 1572607, 1209631, 1048573, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c25811 : search [] 1024 x25811 y25811 33554365 (opens x25811) (succProd x25811) x25811.prod (cands x25811 33554365) = true := by
  decide +kernel

theorem d25811 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25811 y25811 33554365 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c25811

def x26482 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y26482 : List ℕ := [16777183, 4811647, 4194271, 2096893, 2019967, 1572607, 1209631, 1048573, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c26482 : search [] 1024 x26482 y26482 16775137 (opens x26482) (succProd x26482) x26482.prod (cands x26482 16775137) = true := by
  decide +kernel

theorem d26482 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26482 y26482 16775137 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c26482

def x27360 : List ℕ := [25161727, 1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y27360 : List ℕ := [32319487, 27591793, 6749383, 4811647, 4194271, 2019967, 1572607, 1209631, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c27360 : search [] 1024 x27360 y27360 25161727 (opens x27360) (succProd x27360) x27360.prod (cands x27360 25161727) = true := by
  decide +kernel

theorem d27360 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27360 y27360 25161727 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c27360

def x27934 : List ℕ := [1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y27934 : List ℕ := [25161727, 6749383, 4811647, 4194271, 2019967, 1572607, 1209631, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c27934 : search [] 1024 x27934 y27934 16777153 (opens x27934) (succProd x27934) x27934.prod (cands x27934 16777153) = true := by
  decide +kernel

theorem d27934 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27934 y27934 16777153 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c27934

def x28714 : List ℕ := [1209631, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y28714 : List ℕ := [4194271, 1572607, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c28714 : search [] 1024 x28714 y28714 2419261 (opens x28714) (succProd x28714) x28714.prod (cands x28714 2419261) = true := by
  decide +kernel

theorem d28714 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28714 y28714 2419261 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c28714

def x29384 : List ℕ := [4194271, 1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y29384 : List ℕ := [4811647, 2019967, 1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c29384 : search [] 1024 x29384 y29384 4194271 (opens x29384) (succProd x29384) x29384.prod (cands x29384 4194271) = true := by
  decide +kernel

theorem d29384 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29384 y29384 4194271 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c29384

def x30027 : List ℕ := [1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y30027 : List ℕ := [4194271, 2019967, 1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c30027 : search [] 1024 x30027 y30027 3145213 (opens x30027) (succProd x30027) x30027.prod (cands x30027 3145213) = true := by
  decide +kernel

theorem d30027 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30027 y30027 3145213 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c30027

def x30652 : List ℕ := [2019967, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y30652 : List ℕ := [1572607, 1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c30652 : search [] 1024 x30652 y30652 4039933 (opens x30652) (succProd x30652) x30652.prod (cands x30652 4039933) = true := by
  decide +kernel

theorem d30652 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30652 y30652 4039933 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c30652

def x31864 : List ℕ := [1209631, 1048447, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y31864 : List ℕ := [566911, 524287, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c31864 : search [] 1024 x31864 y31864 1209631 (opens x31864) (succProd x31864) x31864.prod (cands x31864 1209631) = true := by
  decide +kernel

theorem d31864 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31864 y31864 1209631 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c31864

def x31605 : List ℕ := [131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y31605 : List ℕ := [524287, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c31605 : search [(x31864, y31864, 1209631)] 1024 x31605 y31605 524281 (opens x31605) (succProd x31605) x31605.prod (cands x31605 524281) = true := by
  decide +kernel

theorem d31605 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31605 y31605 524281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d31864 C) _ _ _ _ (by norm_num) c31605

def x25505 : List ℕ := [131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y25505 : List ℕ := [262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c25505 : search [(x25811, y25811, 33554365), (x26482, y26482, 16775137), (x27360, y27360, 25161727), (x27934, y27934, 16777153), (x28714, y28714, 2419261), (x29384, y29384, 4194271), (x30027, y30027, 3145213), (x30652, y30652, 4039933), (x31605, y31605, 524281)] 1024 x25505 y25505 262141 (opens x25505) (succProd x25505) x25505.prod (cands x25505 262141) = true := by
  decide +kernel

theorem d25505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25505 y25505 262141 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d25811 C | exact d26482 C | exact d27360 C | exact d27934 C | exact d28714 C | exact d29384 C | exact d30027 C | exact d30652 C | exact d31605 C) _ _ _ _ (by norm_num) c25505

def x32800 : List ℕ := [262111, 210943, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y32800 : List ℕ := [504991, 131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c32800 : search [] 1024 x32800 y32800 524221 (opens x32800) (succProd x32800) x32800.prod (cands x32800 524221) = true := by
  decide +kernel

theorem d32800 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32800 y32800 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c32800

def x33828 : List ℕ := [262111, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y33828 : List ℕ := [210943, 131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c33828 : search [] 1024 x33828 y33828 262111 (opens x33828) (succProd x33828) x33828.prod (cands x33828 262111) = true := by
  decide +kernel

theorem d33828 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33828 y33828 262111 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c33828

def x32764 : List ℕ := [37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y32764 : List ℕ := [131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c32764 : search [(x32800, y32800, 524221), (x33828, y33828, 262111)] 1024 x32764 y32764 150361 (opens x32764) (succProd x32764) x32764.prod (cands x32764 150361) = true := by
  decide +kernel

theorem d32764 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32764 y32764 150361 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d32800 C | exact d33828 C) _ _ _ _ (by norm_num) c32764

def x35677 : List ℕ := [8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y35677 : List ℕ := [121951, 108631, 37591, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c35677 : search [] 1024 x35677 y35677 131041 (opens x35677) (succProd x35677) x35677.prod (cands x35677 131041) = true := by
  decide +kernel

theorem d35677 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35677 y35677 131041 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c35677

def x34794 : List ℕ := [8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y34794 : List ℕ := [37591, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c34794 : search [(x35677, y35677, 131041)] 1024 x34794 y34794 65521 (opens x34794) (succProd x34794) x34794.prod (cands x34794 65521) = true := by
  decide +kernel

theorem d34794 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34794 y34794 65521 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d35677 C) _ _ _ _ (by norm_num) c34794

def x36643 : List ℕ := [786271, 524287, 131071, 24571, 9397, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y36643 : List ℕ := [566911, 504991, 210943, 49141, 18793, 13183, 11743, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c36643 : search [] 1024 x36643 y36643 786271 (opens x36643) (succProd x36643) x36643.prod (cands x36643 786271) = true := by
  decide +kernel

theorem d36643 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36643 y36643 786271 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c36643

def x36413 : List ℕ := [131071, 24571, 9397, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y36413 : List ℕ := [210943, 49141, 18793, 13183, 11743, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c36413 : search [(x36643, y36643, 786271)] 1024 x36413 y36413 262141 (opens x36413) (succProd x36413) x36413.prod (cands x36413 262141) = true := by
  decide +kernel

theorem d36413 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36413 y36413 262141 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d36643 C) _ _ _ _ (by norm_num) c36413

def x38231 : List ℕ := [1572511, 210943, 131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y38231 : List ℕ := [33292033, 16158367, 11184127, 4194271, 699007, 524287, 404113, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c38231 : search [] 1024 x38231 y38231 50320321 (opens x38231) (succProd x38231) x38231.prod (cands x38231 50320321) = true := by
  decide +kernel

theorem d38231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38231 y38231 50320321 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c38231

def x39635 : List ℕ := [67108351, 50320351, 22368223, 2419057, 1572511, 1048573, 699007, 524287, 131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y39635 : List ℕ := [4194271, 566911, 404113, 210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c39635 : search [] 1024 x39635 y39635 268433401 (opens x39635) (succProd x39635) x39635.prod (cands x39635 268433401) = true := by
  decide +kernel

theorem d39635 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39635 y39635 268433401 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c39635

def x39620 : List ℕ := [524287, 131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y39620 : List ℕ := [566911, 404113, 210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c39620 : search [(x39635, y39635, 268433401)] 1024 x39620 y39620 524287 (opens x39620) (succProd x39620) x39620.prod (cands x39620 524287) = true := by
  decide +kernel

theorem d39620 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39620 y39620 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d39635 C) _ _ _ _ (by norm_num) c39620

def x39130 : List ℕ := [131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y39130 : List ℕ := [210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c39130 : search [(x39620, y39620, 524287)] 1024 x39130 y39130 262141 (opens x39130) (succProd x39130) x39130.prod (cands x39130 262141) = true := by
  decide +kernel

theorem d39130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39130 y39130 262141 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d39620 C) _ _ _ _ (by norm_num) c39130

def x38084 : List ℕ := [49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y38084 : List ℕ := [121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c38084 : search [(x38231, y38231, 50320321), (x39130, y39130, 262141)] 1024 x38084 y38084 98281 (opens x38084) (succProd x38084) x38084.prod (cands x38084 98281) = true := by
  decide +kernel

theorem d38084 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38084 y38084 98281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d38231 C | exact d39130 C) _ _ _ _ (by norm_num) c38084

def x37789 : List ℕ := [11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y37789 : List ℕ := [13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c37789 : search [(x38084, y38084, 98281)] 1024 x37789 y37789 23485 (opens x37789) (succProd x37789) x37789.prod (cands x37789 23485) = true := by
  decide +kernel

theorem d37789 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37789 y37789 23485 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d38084 C) _ _ _ _ (by norm_num) c37789

def x41368 : List ℕ := [37591, 24571, 13183, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y41368 : List ℕ := [49141, 11743, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c41368 : search [] 1024 x41368 y41368 75181 (opens x41368) (succProd x41368) x41368.prod (cands x41368 75181) = true := by
  decide +kernel

theorem d41368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41368 y41368 75181 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c41368

def x41363 : List ℕ := [13183, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y41363 : List ℕ := [11743, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c41363 : search [(x41368, y41368, 75181)] 1024 x41363 y41363 13183 (opens x41363) (succProd x41363) x41363.prod (cands x41363 13183) = true := by
  decide +kernel

theorem d41363 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41363 y41363 13183 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d41368 C) _ _ _ _ (by norm_num) c41363

def x25171 : List ℕ := [6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y25171 : List ℕ := [4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c25171 : search [(x25505, y25505, 262141), (x32764, y32764, 150361), (x34794, y34794, 65521), (x36413, y36413, 262141), (x37789, y37789, 23485), (x41363, y41363, 13183)] 1024 x25171 y25171 6143 (opens x25171) (succProd x25171) x25171.prod (cands x25171 6143) = true := by
  decide +kernel

theorem d25171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25171 y25171 6143 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d25505 C | exact d32764 C | exact d34794 C | exact d36413 C | exact d37789 C | exact d41363 C) _ _ _ _ (by norm_num) c25171

def x42988 : List ℕ := [131071, 113647, 26161, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y42988 : List ℕ := [262111, 52321, 28411, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c42988 : search [] 1024 x42988 y42988 262141 (opens x42988) (succProd x42988) x42988.prod (cands x42988 262141) = true := by
  decide +kernel

theorem d42988 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42988 y42988 262141 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c42988

def x42733 : List ℕ := [26161, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y42733 : List ℕ := [28411, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c42733 : search [(x42988, y42988, 262141)] 1024 x42733 y42733 52321 (opens x42733) (succProd x42733) x42733.prod (cands x42733 52321) = true := by
  decide +kernel

theorem d42733 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42733 y42733 52321 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d42988 C) _ _ _ _ (by norm_num) c42733

def x45173 : List ℕ := [56821, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y45173 : List ℕ := [504991, 372871, 262111, 210943, 131071, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c45173 : search [] 1024 x45173 y45173 454561 (opens x45173) (succProd x45173) x45173.prod (cands x45173 454561) = true := by
  decide +kernel

theorem d45173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45173 y45173 454561 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c45173

def x44627 : List ℕ := [56821, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y44627 : List ℕ := [262111, 210943, 131071, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c44627 : search [(x45173, y45173, 454561)] 1024 x44627 y44627 227281 (opens x44627) (succProd x44627) x44627.prod (cands x44627 227281) = true := by
  decide +kernel

theorem d44627 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44627 y44627 227281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d45173 C) _ _ _ _ (by norm_num) c44627

def x43927 : List ℕ := [56821, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y43927 : List ℕ := [131071, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c43927 : search [(x44627, y44627, 227281)] 1024 x43927 y43927 113641 (opens x43927) (succProd x43927) x43927.prod (cands x43927 113641) = true := by
  decide +kernel

theorem d43927 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43927 y43927 113641 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d44627 C) _ _ _ _ (by norm_num) c43927

def x45750 : List ℕ := [262111, 210943, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y45750 : List ℕ := [56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c45750 : search [] 1024 x45750 y45750 262111 (opens x45750) (succProd x45750) x45750.prod (cands x45750 262111) = true := by
  decide +kernel

theorem d45750 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45750 y45750 262111 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c45750

def x46847 : List ℕ := [262111, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y46847 : List ℕ := [210943, 56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c46847 : search [] 1024 x46847 y46847 262111 (opens x46847) (succProd x46847) x46847.prod (cands x46847 262111) = true := by
  decide +kernel

theorem d46847 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46847 y46847 262111 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c46847

def x45748 : List ℕ := [131071, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y45748 : List ℕ := [56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c45748 : search [(x45750, y45750, 262111), (x46847, y46847, 262111)] 1024 x45748 y45748 131071 (opens x45748) (succProd x45748) x45748.prod (cands x45748 131071) = true := by
  decide +kernel

theorem d45748 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45748 y45748 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d45750 C | exact d46847 C) _ _ _ _ (by norm_num) c45748

def x47966 : List ℕ := [28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y47966 : List ℕ := [131071, 56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c47966 : search [] 1024 x47966 y47966 113641 (opens x47966) (succProd x47966) x47966.prod (cands x47966 113641) = true := by
  decide +kernel

theorem d47966 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47966 y47966 113641 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c47966

def x48967 : List ℕ := [11743, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y48967 : List ℕ := [8191, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c48967 : search [] 1024 x48967 y48967 11743 (opens x48967) (succProd x48967) x48967.prod (cands x48967 11743) = true := by
  decide +kernel

theorem d48967 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48967 y48967 11743 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c48967

def x49832 : List ℕ := [524287, 15241, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y49832 : List ℕ := [786431, 780287, 757487, 731567, 699007, 528383, 504991, 372871, 262127, 262111, 196583, 195071, 131071, 131063, 66047, 48767, 33023, 16381, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c49832 : search [] 1024 x49832 y49832 524287 (opens x49832) (succProd x49832) x49832.prod (cands x49832 524287) = true := by
  decide +kernel

theorem d49832 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49832 y49832 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c49832

def x49686 : List ℕ := [15241, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y49686 : List ℕ := [262127, 262111, 196583, 195071, 131071, 131063, 66047, 48767, 33023, 16381, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c49686 : search [(x49832, y49832, 524287)] 1024 x49686 y49686 243841 (opens x49686) (succProd x49686) x49686.prod (cands x49686 243841) = true := by
  decide +kernel

theorem d49686 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49686 y49686 243841 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d49832 C) _ _ _ _ (by norm_num) c49686

def x52501 : List ℕ := [131071, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y52501 : List ℕ := [36070961, 33548287, 33292033, 32319487, 31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c52501 : search [] 1024 x52501 y52501 33553921 (opens x52501) (succProd x52501) x52501.prod (cands x52501 33553921) = true := by
  decide +kernel

theorem d52501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52501 y52501 33553921 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c52501

def x51950 : List ℕ := [131071, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y51950 : List ℕ := [33292033, 32319487, 31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c51950 : search [(x52501, y52501, 33553921)] 1024 x51950 y51950 16776961 (opens x51950) (succProd x51950) x51950.prod (cands x51950 16776961) = true := by
  decide +kernel

theorem d51950 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51950 y51950 16776961 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d52501 C) _ _ _ _ (by norm_num) c51950

def x51395 : List ℕ := [131071, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y51395 : List ℕ := [23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c51395 : search [(x51950, y51950, 16776961)] 1024 x51395 y51395 16776961 (opens x51395) (succProd x51395) x51395.prod (cands x51395 16776961) = true := by
  decide +kernel

theorem d51395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51395 y51395 16776961 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d51950 C) _ _ _ _ (by norm_num) c51395

def x53974 : List ℕ := [524287, 243871, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y53974 : List ℕ := [699007, 528383, 504991, 487741, 393143, 372871, 262127, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c53974 : search [] 1024 x53974 y53974 524287 (opens x53974) (succProd x53974) x53974.prod (cands x53974 524287) = true := by
  decide +kernel

theorem d53974 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53974 y53974 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c53974

def x53382 : List ℕ := [243871, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y53382 : List ℕ := [393143, 372871, 262127, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c53382 : search [(x53974, y53974, 524287)] 1024 x53382 y53382 487741 (opens x53382) (succProd x53382) x53382.prod (cands x53382 487741) = true := by
  decide +kernel

theorem d53382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53382 y53382 487741 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d53974 C) _ _ _ _ (by norm_num) c53382

def x54763 : List ℕ := [16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y54763 : List ℕ := [262127, 243871, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c54763 : search [] 1024 x54763 y54763 262081 (opens x54763) (succProd x54763) x54763.prod (cands x54763 262081) = true := by
  decide +kernel

theorem d54763 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54763 y54763 262081 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c54763

def x51191 : List ℕ := [16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y51191 : List ℕ := [131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c51191 : search [(x51395, y51395, 16776961), (x53382, y53382, 487741), (x54763, y54763, 262081)] 1024 x51191 y51191 131041 (opens x51191) (succProd x51191) x51191.prod (cands x51191 131041) = true := by
  decide +kernel

theorem d51191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51191 y51191 131041 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d51395 C | exact d53382 C | exact d54763 C) _ _ _ _ (by norm_num) c51191

def x51121 : List ℕ := [8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y51121 : List ℕ := [15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c51121 : search [(x51191, y51191, 131041)] 1024 x51121 y51121 16381 (opens x51121) (succProd x51121) x51121.prod (cands x51121 16381) = true := by
  decide +kernel

theorem d51121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51121 y51121 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d51191 C) _ _ _ _ (by norm_num) c51121

def x56151 : List ℕ := [7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y56151 : List ℕ := [8191, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c56151 : search [] 1024 x56151 y56151 7621 (opens x56151) (succProd x56151) x56151.prod (cands x56151 7621) = true := by
  decide +kernel

theorem d56151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56151 y56151 7621 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c56151

def x57326 : List ℕ := [524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y57326 : List ℕ := [3348481, 1048573, 1048447, 699007, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c57326 : search [] 1024 x57326 y57326 2097145 (opens x57326) (succProd x57326) x57326.prod (cands x57326 2097145) = true := by
  decide +kernel

theorem d57326 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57326 y57326 2097145 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c57326

def x56788 : List ℕ := [524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y56788 : List ℕ := [699007, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c56788 : search [(x57326, y57326, 2097145)] 1024 x56788 y56788 524287 (opens x56788) (succProd x56788) x56788.prod (cands x56788 524287) = true := by
  decide +kernel

theorem d56788 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56788 y56788 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d57326 C) _ _ _ _ (by norm_num) c56788

def x57870 : List ℕ := [131071, 13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y57870 : List ℕ := [524287, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c57870 : search [] 1024 x57870 y57870 524281 (opens x57870) (succProd x57870) x57870.prod (cands x57870 524281) = true := by
  decide +kernel

theorem d57870 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57870 y57870 524281 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c57870

def x56739 : List ℕ := [13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y56739 : List ℕ := [37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c56739 : search [(x56788, y56788, 524287), (x57870, y57870, 524281)] 1024 x56739 y56739 105457 (opens x56739) (succProd x56739) x56739.prod (cands x56739 105457) = true := by
  decide +kernel

theorem d56739 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56739 y56739 105457 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d56788 C | exact d57870 C) _ _ _ _ (by norm_num) c56739

def x59957 : List ℕ := [1048447, 524287, 210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y59957 : List ℕ := [262111, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c59957 : search [] 1024 x59957 y59957 1048447 (opens x59957) (succProd x59957) x59957.prod (cands x59957 1048447) = true := by
  decide +kernel

theorem d59957 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59957 y59957 1048447 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c59957

def x59580 : List ℕ := [210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y59580 : List ℕ := [26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c59580 : search [(x59957, y59957, 1048447)] 1024 x59580 y59580 210943 (opens x59580) (succProd x59580) x59580.prod (cands x59580 210943) = true := by
  decide +kernel

theorem d59580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59580 y59580 210943 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d59957 C) _ _ _ _ (by norm_num) c59580

def x60656 : List ℕ := [524287, 524221, 262111, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y60656 : List ℕ := [210943, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c60656 : search [] 1024 x60656 y60656 524287 (opens x60656) (succProd x60656) x60656.prod (cands x60656 524287) = true := by
  decide +kernel

theorem d60656 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60656 y60656 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c60656

def x60652 : List ℕ := [131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y60652 : List ℕ := [210943, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c60652 : search [(x60656, y60656, 524287)] 1024 x60652 y60652 131071 (opens x60652) (succProd x60652) x60652.prod (cands x60652 131071) = true := by
  decide +kernel

theorem d60652 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60652 y60652 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d60656 C) _ _ _ _ (by norm_num) c60652

def x59574 : List ℕ := [8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y59574 : List ℕ := [26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c59574 : search [(x59580, y59580, 210943), (x60652, y60652, 131071)] 1024 x59574 y59574 35225 (opens x59574) (succProd x59574) x59574.prod (cands x59574 35225) = true := by
  decide +kernel

theorem d59574 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59574 y59574 35225 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d59580 C | exact d60652 C) _ _ _ _ (by norm_num) c59574

def x59045 : List ℕ := [8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y59045 : List ℕ := [13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c59045 : search [(x59574, y59574, 35225)] 1024 x59045 y59045 8807 (opens x59045) (succProd x59045) x59045.prod (cands x59045 8807) = true := by
  decide +kernel

theorem d59045 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59045 y59045 8807 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d59574 C) _ _ _ _ (by norm_num) c59045

def x63191 : List ℕ := [131071, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y63191 : List ℕ := [2419057, 1935781, 1048447, 786431, 566911, 563663, 528383, 524287, 262111, 225527, 210943, 196583, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c63191 : search [] 1024 x63191 y63191 2097121 (opens x63191) (succProd x63191) x63191.prod (cands x63191 2097121) = true := by
  decide +kernel

theorem d63191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63191 y63191 2097121 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c63191

def x62556 : List ℕ := [131071, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y62556 : List ℕ := [1048447, 786431, 566911, 563663, 528383, 524287, 262111, 225527, 210943, 196583, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c62556 : search [(x63191, y63191, 2097121)] 1024 x62556 y62556 1048561 (opens x62556) (succProd x62556) x62556.prod (cands x62556 1048561) = true := by
  decide +kernel

theorem d62556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62556 y62556 1048561 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d63191 C) _ _ _ _ (by norm_num) c62556

def x63993 : List ℕ := [524287, 210943, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y63993 : List ℕ := [563663, 528383, 262111, 225527, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c63993 : search [] 1024 x63993 y63993 524287 (opens x63993) (succProd x63993) x63993.prod (cands x63993 524287) = true := by
  decide +kernel

theorem d63993 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63993 y63993 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c63993

def x65446 : List ℕ := [262111, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y65446 : List ℕ := [524221, 225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c65446 : search [] 1024 x65446 y65446 524221 (opens x65446) (succProd x65446) x65446.prod (cands x65446 524221) = true := by
  decide +kernel

theorem d65446 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65446 y65446 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c65446

def x65969 : List ℕ := [524287, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y65969 : List ℕ := [262111, 225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c65969 : search [] 1024 x65969 y65969 524287 (opens x65969) (succProd x65969) x65969.prod (cands x65969 524287) = true := by
  decide +kernel

theorem d65969 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65969 y65969 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c65969

def x64954 : List ℕ := [11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y64954 : List ℕ := [225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c64954 : search [(x65446, y65446, 524221), (x65969, y65969, 524287)] 1024 x64954 y64954 187873 (opens x64954) (succProd x64954) x64954.prod (cands x64954 187873) = true := by
  decide +kernel

theorem d64954 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64954 y64954 187873 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d65446 C | exact d65969 C) _ _ _ _ (by norm_num) c64954

def x63754 : List ℕ := [11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y63754 : List ℕ := [131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c63754 : search [(x63993, y63993, 524287), (x64954, y64954, 187873)] 1024 x63754 y63754 187873 (opens x63754) (succProd x63754) x63754.prod (cands x63754 187873) = true := by
  decide +kernel

theorem d63754 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63754 y63754 187873 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d63993 C | exact d64954 C) _ _ _ _ (by norm_num) c63754

def x67920 : List ℕ := [504991, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y67920 : List ℕ := [316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c67920 : search [] 1024 x67920 y67920 504991 (opens x67920) (succProd x67920) x67920.prod (cands x67920 504991) = true := by
  decide +kernel

theorem d67920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67920 y67920 504991 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c67920

def x68930 : List ℕ := [524287, 524221, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y68930 : List ℕ := [757487, 528383, 504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c68930 : search [] 1024 x68930 y68930 524287 (opens x68930) (succProd x68930) x68930.prod (cands x68930 524287) = true := by
  decide +kernel

theorem d68930 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68930 y68930 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c68930

def x68533 : List ℕ := [262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y68533 : List ℕ := [504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c68533 : search [(x68930, y68930, 524287)] 1024 x68533 y68533 524221 (opens x68533) (succProd x68533) x68533.prod (cands x68533 524221) = true := by
  decide +kernel

theorem d68533 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68533 y68533 524221 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d68930 C) _ _ _ _ (by norm_num) c68533

def x70164 : List ℕ := [131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y70164 : List ℕ := [262111, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c70164 : search [] 1024 x70164 y70164 262141 (opens x70164) (succProd x70164) x70164.prod (cands x70164 262141) = true := by
  decide +kernel

theorem d70164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70164 y70164 262141 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c70164

def x67147 : List ℕ := [131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y67147 : List ℕ := [196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c67147 : search [(x67920, y67920, 504991), (x68533, y68533, 524221), (x70164, y70164, 262141)] 1024 x67147 y67147 131071 (opens x67147) (succProd x67147) x67147.prod (cands x67147 131071) = true := by
  decide +kernel

theorem d67147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67147 y67147 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d67920 C | exact d68533 C | exact d70164 C) _ _ _ _ (by norm_num) c67147

def x70931 : List ℕ := [13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y70931 : List ℕ := [131071, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c70931 : search [] 1024 x70931 y70931 105457 (opens x70931) (succProd x70931) x70931.prod (cands x70931 105457) = true := by
  decide +kernel

theorem d70931 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70931 y70931 105457 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c70931

def x71716 : List ℕ := [16381, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y71716 : List ℕ := [39551, 33023, 26573, 18793, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c71716 : search [] 1024 x71716 y71716 32761 (opens x71716) (succProd x71716) x71716.prod (cands x71716 32761) = true := by
  decide +kernel

theorem d71716 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71716 y71716 32761 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c71716

def x72382 : List ℕ := [2113471, 524287, 131071, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y72382 : List ℕ := [16907767, 16777183, 6749383, 4194271, 1209631, 1048573, 1048447, 262111, 210943, 150343, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c72382 : search [] 1024 x72382 y72382 33815521 (opens x72382) (succProd x72382) x72382.prod (cands x72382 33815521) = true := by
  decide +kernel

theorem d72382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72382 y72382 33815521 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c72382

def x73901 : List ℕ := [524287, 150343, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y73901 : List ℕ := [1048573, 1048447, 262111, 210943, 131071, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c73901 : search [] 1024 x73901 y73901 1048573 (opens x73901) (succProd x73901) x73901.prod (cands x73901 1048573) = true := by
  decide +kernel

theorem d73901 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73901 y73901 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c73901

def x73610 : List ℕ := [150343, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y73610 : List ℕ := [262111, 210943, 131071, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c73610 : search [(x73901, y73901, 1048573)] 1024 x73610 y73610 300685 (opens x73610) (succProd x73610) x73610.prod (cands x73610 300685) = true := by
  decide +kernel

theorem d73610 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73610 y73610 300685 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d73901 C) _ _ _ _ (by norm_num) c73610

def x72351 : List ℕ := [33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y72351 : List ℕ := [26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c72351 : search [(x72382, y72382, 33815521), (x73610, y73610, 300685)] 1024 x72351 y72351 66045 (opens x72351) (succProd x72351) x72351.prod (cands x72351 66045) = true := by
  decide +kernel

theorem d72351 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72351 y72351 66045 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d72382 C | exact d73610 C) _ _ _ _ (by norm_num) c72351

def x75120 : List ℕ := [39551, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y75120 : List ℕ := [33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c75120 : search [] 1024 x75120 y75120 79101 (opens x75120) (succProd x75120) x75120.prod (cands x75120 79101) = true := by
  decide +kernel

theorem d75120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75120 y75120 79101 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c75120

def x76116 : List ℕ := [150343, 131071, 53147, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y76116 : List ℕ := [212587, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c76116 : search [] 1024 x76116 y76116 150343 (opens x76116) (succProd x76116) x76116.prod (cands x76116 150343) = true := by
  decide +kernel

theorem d76116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76116 y76116 150343 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c76116

def x75978 : List ℕ := [53147, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y75978 : List ℕ := [39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c75978 : search [(x76116, y76116, 150343)] 1024 x75978 y75978 106293 (opens x75978) (succProd x75978) x75978.prod (cands x75978 106293) = true := by
  decide +kernel

theorem d75978 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75978 y75978 106293 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d76116 C) _ _ _ _ (by norm_num) c75978

def x77190 : List ℕ := [150343, 131071, 66047, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y77190 : List ℕ := [53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c77190 : search [] 1024 x77190 y77190 150343 (opens x77190) (succProd x77190) x77190.prod (cands x77190 150343) = true := by
  decide +kernel

theorem d77190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77190 y77190 150343 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c77190

def x78201 : List ℕ := [79103, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y78201 : List ℕ := [66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c78201 : search [] 1024 x78201 y78201 79103 (opens x78201) (succProd x78201) x78201.prod (cands x78201 79103) = true := by
  decide +kernel

theorem d78201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78201 y78201 79103 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c78201

def x79034 : List ℕ := [150343, 131071, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y79034 : List ℕ := [196583, 112757, 79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c79034 : search [] 1024 x79034 y79034 150343 (opens x79034) (succProd x79034) x79034.prod (cands x79034 150343) = true := by
  decide +kernel

theorem d79034 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79034 y79034 150343 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c79034

def x78967 : List ℕ := [18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y78967 : List ℕ := [112757, 79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c78967 : search [(x79034, y79034, 150343)] 1024 x78967 y78967 75169 (opens x78967) (succProd x78967) x78967.prod (cands x78967 75169) = true := by
  decide +kernel

theorem d78967 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78967 y78967 75169 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d79034 C) _ _ _ _ (by norm_num) c78967

def x77187 : List ℕ := [18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y77187 : List ℕ := [53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c77187 : search [(x77190, y77190, 150343), (x78201, y78201, 79103), (x78967, y78967, 75169)] 1024 x77187 y77187 37585 (opens x77187) (succProd x77187) x77187.prod (cands x77187 37585) = true := by
  decide +kernel

theorem d77187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77187 y77187 37585 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d77190 C | exact d78201 C | exact d78967 C) _ _ _ _ (by norm_num) c77187

def x66694 : List ℕ := [9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y66694 : List ℕ := [11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c66694 : search [(x67147, y67147, 131071), (x70931, y70931, 105457), (x71716, y71716, 32761), (x72351, y72351, 66045), (x75120, y75120, 79101), (x75978, y75978, 106293), (x77187, y77187, 37585)] 1024 x66694 y66694 9397 (opens x66694) (succProd x66694) x66694.prod (cands x66694 9397) = true := by
  decide +kernel

theorem d66694 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66694 y66694 9397 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d67147 C | exact d70931 C | exact d71716 C | exact d72351 C | exact d75120 C | exact d75978 C | exact d77187 C) _ _ _ _ (by norm_num) c66694

def x81154 : List ℕ := [4194271, 524287, 262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y81154 : List ℕ := [16158367, 11184127, 10124287, 1700563, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c81154 : search [] 1024 x81154 y81154 16777081 (opens x81154) (succProd x81154) x81154.prod (cands x81154 16777081) = true := by
  decide +kernel

theorem d81154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81154 y81154 16777081 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c81154

def x80988 : List ℕ := [524287, 262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y80988 : List ℕ := [1700563, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c80988 : search [(x81154, y81154, 16777081)] 1024 x80988 y80988 2097145 (opens x80988) (succProd x80988) x80988.prod (cands x80988 2097145) = true := by
  decide +kernel

theorem d80988 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80988 y80988 2097145 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d81154 C) _ _ _ _ (by norm_num) c80988

def x82276 : List ℕ := [131071, 11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y82276 : List ℕ := [262111, 37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c82276 : search [] 1024 x82276 y82276 262141 (opens x82276) (succProd x82276) x82276.prod (cands x82276 262141) = true := by
  decide +kernel

theorem d82276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82276 y82276 262141 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c82276

def x80686 : List ℕ := [11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y80686 : List ℕ := [37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c80686 : search [(x80988, y80988, 2097145), (x82276, y82276, 262141)] 1024 x80686 y80686 93937 (opens x80686) (succProd x80686) x80686.prod (cands x80686 93937) = true := by
  decide +kernel

theorem d80686 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80686 y80686 93937 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d80988 C | exact d82276 C) _ _ _ _ (by norm_num) c80686

def x83060 : List ℕ := [524287, 131071, 37591, 16381, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y83060 : List ℕ := [504991, 75181, 11743, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c83060 : search [] 1024 x83060 y83060 1048573 (opens x83060) (succProd x83060) x83060.prod (cands x83060 1048573) = true := by
  decide +kernel

theorem d83060 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83060 y83060 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c83060

def x83811 : List ℕ := [131071, 33023, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y83811 : List ℕ := [524287, 262111, 37591, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c83811 : search [] 1024 x83811 y83811 524281 (opens x83811) (succProd x83811) x83811.prod (cands x83811 524281) = true := by
  decide +kernel

theorem d83811 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83811 y83811 524281 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c83811

def x84441 : List ℕ := [33023, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y84441 : List ℕ := [131071, 37591, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c84441 : search [] 1024 x84441 y84441 132089 (opens x84441) (succProd x84441) x84441.prod (cands x84441 132089) = true := by
  decide +kernel

theorem d84441 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84441 y84441 132089 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c84441

def x85850 : List ℕ := [786431, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y85850 : List ℕ := [563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c85850 : search [] 1024 x85850 y85850 786431 (opens x85850) (succProd x85850) x85850.prod (cands x85850 786431) = true := by
  decide +kernel

theorem d85850 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85850 y85850 786431 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c85850

def x86395 : List ℕ := [2096893, 1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y86395 : List ℕ := [3401213, 786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c86395 : search [] 1024 x86395 y86395 4193785 (opens x86395) (succProd x86395) x86395.prod (cands x86395 4193785) = true := by
  decide +kernel

theorem d86395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86395 y86395 4193785 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c86395

def x87598 : List ℕ := [1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y87598 : List ℕ := [1048573, 786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c87598 : search [] 1024 x87598 y87598 2096893 (opens x87598) (succProd x87598) x87598.prod (cands x87598 2096893) = true := by
  decide +kernel

theorem d87598 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87598 y87598 2096893 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c87598

def x86373 : List ℕ := [524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y86373 : List ℕ := [786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c86373 : search [(x86395, y86395, 4193785), (x87598, y87598, 2096893)] 1024 x86373 y86373 524287 (opens x86373) (succProd x86373) x86373.prod (cands x86373 524287) = true := by
  decide +kernel

theorem d86373 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86373 y86373 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d86395 C | exact d87598 C) _ _ _ _ (by norm_num) c86373

def x85370 : List ℕ := [131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y85370 : List ℕ := [316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c85370 : search [(x85850, y85850, 786431), (x86373, y86373, 524287)] 1024 x85370 y85370 524281 (opens x85370) (succProd x85370) x85370.prod (cands x85370 524281) = true := by
  decide +kernel

theorem d85370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85370 y85370 524281 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d85850 C | exact d86373 C) _ _ _ _ (by norm_num) c85370

def x85004 : List ℕ := [37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y85004 : List ℕ := [75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c85004 : search [(x85370, y85370, 524281)] 1024 x85004 y85004 75181 (opens x85004) (succProd x85004) x85004.prod (cands x85004 75181) = true := by
  decide +kernel

theorem d85004 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85004 y85004 75181 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d85370 C) _ _ _ _ (by norm_num) c85004

def x90338 : List ℕ := [13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y90338 : List ℕ := [131063, 76367, 70457, 66047, 48767, 38183, 37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c90338 : search [] 1024 x90338 y90338 105457 (opens x90338) (succProd x90338) x90338.prod (cands x90338 105457) = true := by
  decide +kernel

theorem d90338 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90338 y90338 105457 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c90338

def x89734 : List ℕ := [13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y89734 : List ℕ := [48767, 38183, 37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c89734 : search [(x90338, y90338, 105457)] 1024 x89734 y89734 52729 (opens x89734) (succProd x89734) x89734.prod (cands x89734 52729) = true := by
  decide +kernel

theorem d89734 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89734 y89734 52729 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d90338 C) _ _ _ _ (by norm_num) c89734

def x89146 : List ℕ := [13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y89146 : List ℕ := [37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c89146 : search [(x89734, y89734, 52729)] 1024 x89146 y89146 26365 (opens x89146) (succProd x89146) x89146.prod (cands x89146 26365) = true := by
  decide +kernel

theorem d89146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89146 y89146 26365 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d89734 C) _ _ _ _ (by norm_num) c89146

def x90906 : List ℕ := [14207, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y90906 : List ℕ := [16381, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c90906 : search [] 1024 x90906 y90906 14207 (opens x90906) (succProd x90906) x90906.prod (cands x90906 14207) = true := by
  decide +kernel

theorem d90906 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90906 y90906 14207 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c90906

def x92583 : List ℕ := [70457, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y92583 : List ℕ := [75181, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c92583 : search [] 1024 x92583 y92583 70457 (opens x92583) (succProd x92583) x92583.prod (cands x92583 70457) = true := by
  decide +kernel

theorem d92583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92583 y92583 70457 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c92583

def x93393 : List ℕ := [210943, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y93393 : List ℕ := [786431, 563663, 528383, 524287, 393143, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c93393 : search [] 1024 x93393 y93393 843769 (opens x93393) (succProd x93393) x93393.prod (cands x93393 843769) = true := by
  decide +kernel

theorem d93393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93393 y93393 843769 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c93393

def x94116 : List ℕ := [524287, 393143, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y94116 : List ℕ := [566911, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c94116 : search [] 1024 x94116 y94116 1048573 (opens x94116) (succProd x94116) x94116.prod (cands x94116 1048573) = true := by
  decide +kernel

theorem d94116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94116 y94116 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c94116

def x95537 : List ℕ := [2405791, 566911, 563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y95537 : List ℕ := [4194271, 1048573, 528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c95537 : search [] 1024 x95537 y95537 4811581 (opens x95537) (succProd x95537) x95537.prod (cands x95537 4811581) = true := by
  decide +kernel

theorem d95537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95537 y95537 4811581 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c95537

def x96269 : List ℕ := [524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y96269 : List ℕ := [563663, 528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c96269 : search [] 1024 x96269 y96269 524287 (opens x96269) (succProd x96269) x96269.prod (cands x96269 524287) = true := by
  decide +kernel

theorem d96269 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96269 y96269 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c96269

def x94792 : List ℕ := [524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y94792 : List ℕ := [393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c94792 : search [(x95537, y95537, 4811581), (x96269, y96269, 524287)] 1024 x94792 y94792 524287 (opens x94792) (succProd x94792) x94792.prod (cands x94792 524287) = true := by
  decide +kernel

theorem d94792 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94792 y94792 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d95537 C | exact d96269 C) _ _ _ _ (by norm_num) c94792

def x93259 : List ℕ := [75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y93259 : List ℕ := [79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c93259 : search [(x93393, y93393, 843769), (x94116, y94116, 1048573), (x94792, y94792, 524287)] 1024 x93259 y93259 75181 (opens x93259) (succProd x93259) x93259.prod (cands x93259 75181) = true := by
  decide +kernel

theorem d93259 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93259 y93259 75181 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d93393 C | exact d94116 C | exact d94792 C) _ _ _ _ (by norm_num) c93259

def x92458 : List ℕ := [37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y92458 : List ℕ := [53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c92458 : search [(x92583, y92583, 70457), (x93259, y93259, 75181)] 1024 x92458 y92458 37591 (opens x92458) (succProd x92458) x92458.prod (cands x92458 37591) = true := by
  decide +kernel

theorem d92458 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92458 y92458 37591 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d92583 C | exact d93259 C) _ _ _ _ (by norm_num) c92458

def x97940 : List ℕ := [16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y97940 : List ℕ := [39551, 38183, 37591, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c97940 : search [] 1024 x97940 y97940 32761 (opens x97940) (succProd x97940) x97940.prod (cands x97940 32761) = true := by
  decide +kernel

theorem d97940 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97940 y97940 32761 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c97940

def x91753 : List ℕ := [16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y91753 : List ℕ := [14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c91753 : search [(x92458, y92458, 37591), (x97940, y97940, 32761)] 1024 x91753 y91753 16381 (opens x91753) (succProd x91753) x91753.prod (cands x91753 16381) = true := by
  decide +kernel

theorem d91753 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91753 y91753 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d92458 C | exact d97940 C) _ _ _ _ (by norm_num) c91753

def x98868 : List ℕ := [11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y98868 : List ℕ := [26573, 26161, 16381, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c98868 : search [] 1024 x98868 y98868 23485 (opens x98868) (succProd x98868) x98868.prod (cands x98868 23485) = true := by
  decide +kernel

theorem d98868 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98868 y98868 23485 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c98868

def x99663 : List ℕ := [37591, 16381, 13183, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y99663 : List ℕ := [33023, 14207, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c99663 : search [] 1024 x99663 y99663 37591 (opens x99663) (succProd x99663) x99663.prod (cands x99663 37591) = true := by
  decide +kernel

theorem d99663 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99663 y99663 37591 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c99663

def x99393 : List ℕ := [13183, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y99393 : List ℕ := [11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c99393 : search [(x99663, y99663, 37591)] 1024 x99393 y99393 13183 (opens x99393) (succProd x99393) x99393.prod (cands x99393 13183) = true := by
  decide +kernel

theorem d99393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99393 y99393 13183 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d99663 C) _ _ _ _ (by norm_num) c99393

def x100807 : List ℕ := [909247, 524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y100807 : List ℕ := [1674271, 1048573, 504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c100807 : search [] 1024 x100807 y100807 1818493 (opens x100807) (succProd x100807) x100807.prod (cands x100807 1818493) = true := by
  decide +kernel

theorem d100807 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100807 y100807 1818493 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c100807

def x101553 : List ℕ := [1048573, 524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y101553 : List ℕ := [2019967, 1674271, 909247, 504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c101553 : search [] 1024 x101553 y101553 2097145 (opens x101553) (succProd x101553) x101553.prod (cands x101553 2097145) = true := by
  decide +kernel

theorem d101553 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101553 y101553 2097145 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c101553

def x101374 : List ℕ := [524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y101374 : List ℕ := [909247, 504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c101374 : search [(x101553, y101553, 2097145)] 1024 x101374 y101374 524287 (opens x101374) (succProd x101374) x101374.prod (cands x101374 524287) = true := by
  decide +kernel

theorem d101374 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101374 y101374 524287 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d101553 C) _ _ _ _ (by norm_num) c101374

def x100635 : List ℕ := [26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y100635 : List ℕ := [13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c100635 : search [(x100807, y100807, 1818493), (x101374, y101374, 524287)] 1024 x100635 y100635 52321 (opens x100635) (succProd x100635) x100635.prod (cands x100635 52321) = true := by
  decide +kernel

theorem d100635 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100635 y100635 52321 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d100807 C | exact d101374 C) _ _ _ _ (by norm_num) c100635

def x103079 : List ℕ := [8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y103079 : List ℕ := [14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c103079 : search [] 1024 x103079 y103079 16381 (opens x103079) (succProd x103079) x103079.prod (cands x103079 16381) = true := by
  decide +kernel

theorem d103079 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103079 y103079 16381 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c103079

def x83793 : List ℕ := [8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y83793 : List ℕ := [9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c83793 : search [(x83811, y83811, 524281), (x84441, y84441, 132089), (x85004, y85004, 75181), (x89146, y89146, 26365), (x90906, y90906, 14207), (x91753, y91753, 16381), (x98868, y98868, 23485), (x99393, y99393, 13183), (x100635, y100635, 52321), (x103079, y103079, 16381)] 1024 x83793 y83793 8191 (opens x83793) (succProd x83793) x83793.prod (cands x83793 8191) = true := by
  decide +kernel

theorem d83793 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83793 y83793 8191 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d83811 C | exact d84441 C | exact d85004 C | exact d89146 C | exact d90906 C | exact d91753 C | exact d98868 C | exact d99393 C | exact d100635 C | exact d103079 C) _ _ _ _ (by norm_num) c83793

def x103797 : List ℕ := [35227, 18793, 9397, 8807, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y103797 : List ℕ := [13183, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c103797 : search [] 1024 x103797 y103797 70453 (opens x103797) (succProd x103797) x103797.prod (cands x103797 70453) = true := by
  decide +kernel

theorem d103797 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103797 y103797 70453 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c103797

def x104515 : List ℕ := [9397, 127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y104515 : List ℕ := [9887, 8807, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c104515 : search [] 1024 x104515 y104515 9397 (opens x104515) (succProd x104515) x104515.prod (cands x104515 9397) = true := by
  decide +kernel

theorem d104515 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104515 y104515 9397 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c104515

def x103768 : List ℕ := [127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y103768 : List ℕ := [8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c103768 : search [(x103797, y103797, 70453), (x104515, y104515, 9397)] 1024 x103768 y103768 8065 (opens x103768) (succProd x103768) x103768.prod (cands x103768 8065) = true := by
  decide +kernel

theorem d103768 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103768 y103768 8065 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d103797 C | exact d104515 C) _ _ _ _ (by norm_num) c103768

def x42720 : List ℕ := [127, 103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y42720 : List ℕ := [6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c42720 : search [(x42733, y42733, 52321), (x43927, y43927, 113641), (x45748, y45748, 131071), (x47966, y47966, 113641), (x48967, y48967, 11743), (x49686, y49686, 243841), (x51121, y51121, 16381), (x56151, y56151, 7621), (x56739, y56739, 105457), (x59045, y59045, 8807), (x62556, y62556, 1048561), (x63754, y63754, 187873), (x66694, y66694, 9397), (x80686, y80686, 93937), (x83060, y83060, 1048573), (x83793, y83793, 8191), (x103768, y103768, 8065)] 1024 x42720 y42720 4033 (opens x42720) (succProd x42720) x42720.prod (cands x42720 4033) = true := by
  decide +kernel

theorem d42720 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42720 y42720 4033 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d42733 C | exact d43927 C | exact d45748 C | exact d47966 C | exact d48967 C | exact d49686 C | exact d51121 C | exact d56151 C | exact d56739 C | exact d59045 C | exact d62556 C | exact d63754 C | exact d66694 C | exact d80686 C | exact d83060 C | exact d83793 C | exact d103768 C) _ _ _ _ (by norm_num) c42720

def x105423 : List ℕ := [103, 43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y105423 : List ℕ := [127, 73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c105423 : search [] 1024 x105423 y105423 103 (opens x105423) (succProd x105423) x105423.prod (cands x105423 103) = true := by
  decide +kernel

theorem d105423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105423 y105423 103 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c105423

def x23001 : List ℕ := [43, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y23001 : List ℕ := [73, 47, 5503, 3]

set_option maxHeartbeats 0 in
theorem c23001 : search [(x23050, y23050, 12721), (x24196, y24196, 4127), (x25171, y25171, 6143), (x42720, y42720, 4033), (x105423, y105423, 103)] 1024 x23001 y23001 85 (opens x23001) (succProd x23001) x23001.prod (cands x23001 85) = true := by
  decide +kernel

theorem d23001 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23001 y23001 85 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d23050 C | exact d24196 C | exact d25171 C | exact d42720 C | exact d105423 C) _ _ _ _ (by norm_num) c23001

def x106478 : List ℕ := [733, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y106478 : List ℕ := [1033, 823, 751, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c106478 : search [] 1024 x106478 y106478 1465 (opens x106478) (succProd x106478) x106478.prod (cands x106478 1465) = true := by
  decide +kernel

theorem d106478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106478 y106478 1465 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c106478

def x107537 : List ℕ := [210943, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y107537 : List ℕ := [26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c107537 : search [] 1024 x107537 y107537 210943 (opens x107537) (succProd x107537) x107537.prod (cands x107537 210943) = true := by
  decide +kernel

theorem d107537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107537 y107537 210943 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c107537

def x108584 : List ℕ := [262111, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y108584 : List ℕ := [335161, 210943, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c108584 : search [] 1024 x108584 y108584 262111 (opens x108584) (succProd x108584) x108584.prod (cands x108584 262111) = true := by
  decide +kernel

theorem d108584 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108584 y108584 262111 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c108584

def x108298 : List ℕ := [131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y108298 : List ℕ := [210943, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c108298 : search [(x108584, y108584, 262111)] 1024 x108298 y108298 131071 (opens x108298) (succProd x108298) x108298.prod (cands x108298 131071) = true := by
  decide +kernel

theorem d108298 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108298 y108298 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d108584 C) _ _ _ _ (by norm_num) c108298

def x109641 : List ℕ := [8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y109641 : List ℕ := [131071, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c109641 : search [] 1024 x109641 y109641 131041 (opens x109641) (succProd x109641) x109641.prod (cands x109641 131041) = true := by
  decide +kernel

theorem d109641 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109641 y109641 131041 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c109641

def x107521 : List ℕ := [1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y107521 : List ℕ := [3253, 823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c107521 : search [(x107537, y107537, 210943), (x108298, y108298, 131071), (x109641, y109641, 131041)] 1024 x107521 y107521 3253 (opens x107521) (succProd x107521) x107521.prod (cands x107521 3253) = true := by
  decide +kernel

theorem d107521 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107521 y107521 3253 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d107537 C | exact d108298 C | exact d109641 C) _ _ _ _ (by norm_num) c107521

def x107076 : List ℕ := [751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y107076 : List ℕ := [823, 733, 73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c107076 : search [(x107521, y107521, 3253)] 1024 x107076 y107076 1501 (opens x107076) (succProd x107076) x107076.prod (cands x107076 1501) = true := by
  decide +kernel

theorem d107076 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107076 y107076 1501 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d107521 C) _ _ _ _ (by norm_num) c107076

def x106467 : List ℕ := [103, 47, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y106467 : List ℕ := [73, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c106467 : search [(x106478, y106478, 1465), (x107076, y107076, 1501)] 1024 x106467 y106467 103 (opens x106467) (succProd x106467) x106467.prod (cands x106467 103) = true := by
  decide +kernel

theorem d106467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106467 y106467 103 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d106478 C | exact d107076 C) _ _ _ _ (by norm_num) c106467

def x112556 : List ℕ := [4194271, 131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y112556 : List ℕ := [17137663, 2125471, 1723807, 1209631, 962431, 524287, 372871, 240607, 210943, 149503, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c112556 : search [] 1024 x112556 y112556 16777081 (opens x112556) (succProd x112556) x112556.prod (cands x112556 16777081) = true := by
  decide +kernel

theorem d112556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112556 y112556 16777081 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c112556

def x112214 : List ℕ := [131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y112214 : List ℕ := [2125471, 1723807, 1209631, 962431, 524287, 372871, 240607, 210943, 149503, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c112214 : search [(x112556, y112556, 16777081)] 1024 x112214 y112214 4194241 (opens x112214) (succProd x112214) x112214.prod (cands x112214 4194241) = true := by
  decide +kernel

theorem d112214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112214 y112214 4194241 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d112556 C) _ _ _ _ (by norm_num) c112214

def x113647 : List ℕ := [16381, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y113647 : List ℕ := [149503, 131071, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c113647 : search [] 1024 x113647 y113647 131041 (opens x113647) (succProd x113647) x113647.prod (cands x113647 131041) = true := by
  decide +kernel

theorem d113647 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113647 y113647 131041 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c113647

def x114351 : List ℕ := [210943, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y114351 : List ℕ := [262111, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c114351 : search [] 1024 x114351 y114351 421885 (opens x114351) (succProd x114351) x114351.prod (cands x114351 421885) = true := by
  decide +kernel

theorem d114351 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114351 y114351 421885 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c114351

def x115493 : List ℕ := [524287, 262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y115493 : List ℕ := [1048573, 524221, 210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c115493 : search [] 1024 x115493 y115493 1048573 (opens x115493) (succProd x115493) x115493.prod (cands x115493 1048573) = true := by
  decide +kernel

theorem d115493 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115493 y115493 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c115493

def x114901 : List ℕ := [262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y114901 : List ℕ := [210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c114901 : search [(x115493, y115493, 1048573)] 1024 x114901 y114901 524221 (opens x114901) (succProd x114901) x114901.prod (cands x114901 524221) = true := by
  decide +kernel

theorem d114901 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114901 y114901 524221 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d115493 C) _ _ _ _ (by norm_num) c114901

def x114346 : List ℕ := [18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y114346 : List ℕ := [66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c114346 : search [(x114351, y114351, 421885), (x114901, y114901, 524221)] 1024 x114346 y114346 74161 (opens x114346) (succProd x114346) x114346.prod (cands x114346 74161) = true := by
  decide +kernel

theorem d114346 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114346 y114346 74161 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d114351 C | exact d114901 C) _ _ _ _ (by norm_num) c114346

def x117427 : List ℕ := [1048447, 524287, 131071, 52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y117427 : List ℕ := [1048573, 262111, 149503, 66943, 18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c117427 : search [] 1024 x117427 y117427 1048447 (opens x117427) (succProd x117427) x117427.prod (cands x117427 1048447) = true := by
  decide +kernel

theorem d117427 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117427 y117427 1048447 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c117427

def x116929 : List ℕ := [131071, 52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y116929 : List ℕ := [149503, 66943, 18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c116929 : search [(x117427, y117427, 1048447)] 1024 x116929 y116929 131071 (opens x116929) (succProd x116929) x116929.prod (cands x116929 131071) = true := by
  decide +kernel

theorem d116929 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116929 y116929 131071 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d117427 C) _ _ _ _ (by norm_num) c116929

def x118470 : List ℕ := [26161, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y118470 : List ℕ := [52321, 18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c118470 : search [] 1024 x118470 y118470 52321 (opens x118470) (succProd x118470) x118470.prod (cands x118470 52321) = true := by
  decide +kernel

theorem d118470 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118470 y118470 52321 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c118470

def x116920 : List ℕ := [8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y116920 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c116920 : search [(x116929, y116929, 131071), (x118470, y118470, 52321)] 1024 x116920 y116920 16381 (opens x116920) (succProd x116920) x116920.prod (cands x116920 16381) = true := by
  decide +kernel

theorem d116920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116920 y116920 16381 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d116929 C | exact d118470 C) _ _ _ _ (by norm_num) c116920

def x119463 : List ℕ := [523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y119463 : List ℕ := [8191, 823, 733, 47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c119463 : search [] 1024 x119463 y119463 8353 (opens x119463) (succProd x119463) x119463.prod (cands x119463 8353) = true := by
  decide +kernel

theorem d119463 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119463 y119463 8353 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c119463

def x112159 : List ℕ := [127, 103, 73, 37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y112159 : List ℕ := [47, 43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c112159 : search [(x112214, y112214, 4194241), (x113647, y113647, 131041), (x114346, y114346, 74161), (x116920, y116920, 16381), (x119463, y119463, 8353)] 1024 x112159 y112159 127 (opens x112159) (succProd x112159) x112159.prod (cands x112159 127) = true := by
  decide +kernel

theorem d112159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112159 y112159 127 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d112214 C | exact d113647 C | exact d114346 C | exact d116920 C | exact d119463 C) _ _ _ _ (by norm_num) c112159

def x106299 : List ℕ := [37, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y106299 : List ℕ := [43, 5503, 3]

set_option maxHeartbeats 0 in
theorem c106299 : search [(x106467, y106467, 103), (x112159, y112159, 127)] 1024 x106299 y106299 37 (opens x106299) (succProd x106299) x106299.prod (cands x106299 37) = true := by
  decide +kernel

theorem d106299 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106299 y106299 37 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d106467 C | exact d112159 C) _ _ _ _ (by norm_num) c106299

def x121251 : List ℕ := [8191, 6007, 823, 751, 733, 607, 127, 103, 47, 43, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y121251 : List ℕ := [1213, 151, 37, 5503, 3]

set_option maxHeartbeats 0 in
theorem c121251 : search [] 1024 x121251 y121251 16381 (opens x121251) (succProd x121251) x121251.prod (cands x121251 16381) = true := by
  decide +kernel

theorem d121251 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121251 y121251 16381 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by norm_num) c121251

def x121234 : List ℕ := [47, 43, 19, 13, 11, 7, 5, 23, 367, 31, 61]
def y121234 : List ℕ := [37, 5503, 3]

set_option maxHeartbeats 0 in
theorem c121234 : search [(x121251, y121251, 16381)] 1024 x121234 y121234 93 (opens x121234) (succProd x121234) x121234.prod (cands x121234 93) = true := by
  decide +kernel

theorem d121234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121234 y121234 93 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d121251 C) _ _ _ _ (by norm_num) c121234

def x121231 : List ℕ := [19, 13, 11, 7, 5, 23, 367, 31, 61]
def y121231 : List ℕ := [37, 5503, 3]

set_option maxHeartbeats 0 in
theorem c121231 : search [(x121234, y121234, 93)] 1024 x121231 y121231 37 (opens x121231) (succProd x121231) x121231.prod (cands x121231 37) = true := by
  decide +kernel

theorem d121231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121231 y121231 37 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d121234 C) _ _ _ _ (by norm_num) c121231

def x5 : List ℕ := [13, 11, 7, 5, 23, 367, 31, 61]
def y5 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c5 : search [(x24, y24, 1025), (x2562, y2562, 383), (x23001, y23001, 85), (x106299, y106299, 37), (x121231, y121231, 37)] 1024 x5 y5 13 (opens x5) (succProd x5) x5.prod (cands x5 13) = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 13 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact d24 C | exact d2562 C | exact d23001 C | exact d106299 C | exact d121231 C) _ _ _ _ (by norm_num) c5

def x3 : List ℕ := [7, 5, 23, 367, 31, 61]
def y3 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c3 : search [(x5, y5, 13)] 1024 x3 y3 7 (opens x3) (succProd x3) x3.prod (cands x3 7) = true := by
  decide +kernel

theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 7 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d5 C) _ _ _ _ (by norm_num) c3

def x0 : List ℕ := [23, 367, 31, 61]
def y0 : List ℕ := [5503, 3]

set_option maxHeartbeats 0 in
theorem c0 : search [(x3, y3, 7)] 1024 x0 y0 3 (opens x0) (succProd x0) x0.prod (cands x0 3) = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (by intro X Y N h; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩ <;> first | exact d3 C) _ _ _ _ (by norm_num) c0

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨63, fun n h hS he hodd c367 c5503 => ?_⟩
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
  have h367P : 367 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, c367, hn0⟩⟩, by simp⟩
  have h5503P : 5503 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c5503 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h367P h5503P
  generalize padicValNat 2 n = m at E hm hodd
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hodd
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 367 h367P (by norm_num)
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 * 3 ^ 5 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 3 ^ 5) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h3m hd).mul_right _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (3 ^ 5) 3]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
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
      hm := hm }
  refine d0 C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [y0, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_odd_part2


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos1052_z3_e5_odd_part2.step_proof

private theorem reconstruct_upn {a e z : ℕ} {R : Finset ℕ}
    (ha : 1 ≤ a) (he : 2 ≤ e) (hzp : z.Prime) (hz2 : z ≠ 2)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (hbal : (1 + 2 ^ a) * (1 + z ^ e) * ∏ p ∈ R, (1 + p) = 2 * (2 ^ a * z ^ e * ∏ p ∈ R, p)) :
    let n := 2 ^ a * z ^ e * ∏ p ∈ R, p
    Erdos1052.IsUnitaryPerfect n ∧
    padicValNat 2 n = a ∧
    n.factorization z = e ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    (∀ p : ℕ, p.Prime → (p ∣ n ↔ p = 2 ∨ p = z ∨ p ∈ R)) := by
  classical
  set n := 2 ^ a * z ^ e * ∏ p ∈ R, p
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hze0 : z ^ e ≠ 0 := pow_ne_zero e hzp.ne_zero
  have hR0 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
  have hn0 : n ≠ 0 := mul_ne_zero (mul_ne_zero h2a0 hze0) hR0
  have n_fac : ∀ q : ℕ, n.factorization q =
      if q = 2 then a else if q = z then e else if q ∈ R then 1 else 0 := by
    intro q
    dsimp [n]
    rw [Nat.factorization_mul (mul_ne_zero h2a0 hze0) hR0,
        Nat.factorization_mul h2a0 hze0,
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hzp,
        Nat.factorization_prod (fun p hp => (hR p hp).1.ne_zero),
        Finsupp.finsetSum_apply]
    have hsum : ∑ p ∈ R, p.factorization q = if q ∈ R then 1 else 0 := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(hR p hp).1.factorization, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' R q (fun _ => 1)
    rw [hsum, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hq2 : q = 2
    · subst hq2
      have h2R : (2 : ℕ) ∉ R := fun h => (hR 2 h).2.1 rfl
      simp [hz2, h2R]
    · by_cases hqz : q = z
      · subst hqz
        have hqR : q ∉ R := fun h => (hR q h).2.2 rfl
        simp [hq2, Ne.symm hq2, hqR]
      · simp [hq2, hqz, Ne.symm hq2, Ne.symm hqz]
  have n_pf : n.primeFactors = insert 2 (insert z R) := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, n_fac]
    by_cases hq2 : q = 2
    · subst hq2; simp; omega
    · by_cases hqz : q = z
      · subst hqz; simp [hq2]; omega
      · by_cases hqR : q ∈ R <;> simp [hq2, hqz, hqR]
  have h2_notin : (2 : ℕ) ∉ insert z R := by
    simp only [Finset.mem_insert]
    rintro (h | h)
    · exact hz2 h.symm
    · exact (hR 2 h).2.1 rfl
  have hz_notin : z ∉ R := fun h => (hR z h).2.2 rfl
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ a) * (1 + z ^ e) * ∏ p ∈ R, (1 + p) := by
    rw [n_pf, Finset.prod_insert h2_notin, Finset.prod_insert hz_notin]
    have e2 : n.factorization 2 = a := by rw [n_fac]; simp
    have ez : n.factorization z = e := by rw [n_fac]; simp [hz2]
    have eR : ∏ p ∈ R, (1 + p ^ n.factorization p) = ∏ p ∈ R, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ep : n.factorization p = 1 := by
        rw [n_fac]; simp [(hR p hp).2.1, (hR p hp).2.2, hp]
      rw [ep, pow_one]
    rw [e2, ez, eR, mul_assoc]
  have hupn : Erdos1052.IsUnitaryPerfect n := by
    have hs1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn0
    have hs2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0
    rw [hs2, hprod_eq] at hs1
    refine ⟨?_, Nat.pos_of_ne_zero hn0⟩
    omega
  have hpad : padicValNat 2 n = a := by
    rw [← Nat.factorization_def n Nat.prime_two, n_fac]; simp
  have hfz : n.factorization z = e := by
    rw [n_fac]; simp [hz2]
  have honly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z := by
    intro p
    constructor
    · rintro ⟨hpp, hp2, hp2n⟩
      have hle2 := (hpp.pow_dvd_iff_le_factorization hn0).mp hp2n
      rw [n_fac] at hle2
      by_cases hpz : p = z
      · exact hpz
      · by_cases hpR : p ∈ R <;> simp [hp2, hpz, hpR] at hle2
    · rintro rfl
      refine ⟨hzp, hz2, (hzp.pow_dvd_iff_le_factorization hn0).mpr ?_⟩
      rw [hfz]; exact he
  have hdvd_iff : ∀ p : ℕ, p.Prime → (p ∣ n ↔ p = 2 ∨ p = z ∨ p ∈ R) := by
    intro p hpp
    have : p ∣ n ↔ p ∈ n.primeFactors := by
      simp [Nat.mem_primeFactors, hpp, hn0]
    rw [this, n_pf, Finset.mem_insert, Finset.mem_insert]
  exact ⟨hupn, hpad, hfz, honly, hdvd_iff⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem f2825_ok :
    let F : Finset ℕ := {5, 7, 11, 13, 19, 23, 31, 61, 367}
    (∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
    (∏ p ∈ F, (1 + p)) = 2826059120640 ∧
    (∏ p ∈ F, p) = 1517899828445 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.H1 := by
  classical
  obtain ⟨A, hA⟩ := anc_solved
  refine ⟨A, ?_⟩
  intro b U _ hconj _ _ _ _
  obtain ⟨hU, _, hb2, _, hE⟩ := hconj
  let F : Finset ℕ := {5, 7, 11, 13, 19, 23, 31, 61, 367}
  let R : Finset ℕ := U ∪ F
  obtain ⟨hF, hp1, hp0⟩ := f2825_ok
  have hdisj : Disjoint U F := Finset.disjoint_left.mpr fun q hqU hqF => by
    have hnot := (hU q hqU).2
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hqF hnot
    rcases hqF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnot
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpU | hpF
    · obtain ⟨hpp, hnot⟩ := hU p hpU
      exact ⟨hpp, fun e => hnot (by subst e; simp), fun e => hnot (by subst e; simp)⟩
    · exact hF p hpF
  have hbal : (1 + 2 ^ (23 + b)) * (1 + 3 ^ 5) * ∏ p ∈ R, (1 + p) =
      2 * (2 ^ (23 + b) * 3 ^ 5 * ∏ p ∈ R, p) := by
    rw [Finset.prod_union hdisj, Finset.prod_union hdisj, hp1, hp0]
    have hc : ∏ p ∈ U, (1 + p) = ∏ q ∈ U, (q + 1) := Finset.prod_congr rfl fun q _ => Nat.add_comm 1 q
    rw [hc]
    have hm := congrArg (· * 41100885) hE
    change ((2 ^ (23 + b) + 1) * ∏ q ∈ U, (q + 1)) * 41100885 =
      (2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q) * 41100885 at hm
    rw [pow_add 2 23 b] at hm ⊢
    linarith
  obtain ⟨hupn, hpad, hfz, honly, hdvd⟩ :=
    reconstruct_upn (a := 23 + b) (e := 5) (z := 3) (R := R)
      (by omega) (by decide) Nat.prime_three (by decide) hR hbal
  have h367 : 367 ∣ 2 ^ (23 + b) * 3 ^ 5 * ∏ p ∈ R, p :=
    (hdvd 367 (by norm_num)).mpr (Or.inr (Or.inr (Finset.mem_union_right U (by decide))))
  have hno5503 : ¬ 5503 ∣ 2 ^ (23 + b) * 3 ^ 5 * ∏ p ∈ R, p := by
    rw [hdvd 5503 (by norm_num)]
    rintro (h | h | h)
    · norm_num at h
    · norm_num at h
    · rcases Finset.mem_union.mp h with hU5 | hF5
      · exact (hU 5503 hU5).2 (by simp)
      · revert hF5; decide
  have hle := hA _ hupn honly hfz (by rw [hpad]; omega) h367 hno5503
  rw [hpad] at hle
  omega
