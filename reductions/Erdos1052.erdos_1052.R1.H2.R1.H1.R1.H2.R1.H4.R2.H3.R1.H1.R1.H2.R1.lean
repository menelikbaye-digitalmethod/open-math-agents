import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1

/-! The case of a single repeated odd prime 11. The exact window verifier is adapted from the merged finite-window proofs. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq one_add_pow_dvd_of_odd_mul)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` is a parameter.

/-- The products of the sublists of a list that are at most `N`. -/
private def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
private def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
private def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
private def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
private def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
private def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
private def candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
private def cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N

/-- Membership in a list, as a computation on numerals. -/
private def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
private def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
private def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
private def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
private def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The weight of `X` alone is already too large. -/
private def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- The number of `j ≥ 1` with `z ^ j ≤ N`: the fibers `2 ^ k * z ^ j - 1` that are bounded one by one. -/
private def jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
private def lowOkA (b z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * (z ^ b + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ 64 * z ^ b * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
private def lowOk (b z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA b z (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`, `K' = 1 + z ^ e`,
`32 ≤ e`, `m = 2 mod 4`). -/
private structure Ctx (b z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 5 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ b + 1) / (z : ℚ) ^ b
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
private def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

private theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

private theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

private theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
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

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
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

private theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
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

private theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

private theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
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

private theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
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

private theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

private theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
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

private theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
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

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h5, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

private theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 5 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 5 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
private theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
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

private theorem cand_mem {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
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
    refine mem_opens hcX (fun e => C.hc5 p hp (e ▸ hcp)) fun x hx hcx => ?_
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
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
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

private theorem extend {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N N' : ℕ}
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

private theorem up_kill {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N : ℕ}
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
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') :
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

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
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

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
private theorem zfib {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := zfib hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

private theorem final_ineq {b z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (z ^ b + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ b * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ b + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ b * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

private theorem low_kill {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk b z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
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
    refine mem_opens hcX (fun e => C.hc5 q hqP (e ▸ (hg q).1))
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
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf z N * ((z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3)) := by
    refine zfib hz4 hN5 (jOf z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.hz hz2 (C.hP q hqP).1 (C.hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.hz Nat.prime_two).mp (C.hz.dvd_of_dvd_pow hzq)
    exact hz2 this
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
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf z N) := by
    have h1 : 3 < z ^ (1 + jOf z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf z N)]
      ring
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
  have hfin := final_ineq hz4 hN5 hPipos hnum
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
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
              ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y`
the closure moves to `y`, without `y` the search goes on in the same window. -/
private def search (b z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA b z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search b z holes f X Y (2 * N - 1) O S Pi (candsA z O (2 * N - 1))
      | some (y, r) =>
        search b z holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA z (opensCons y X O) y) &&
          search b z holes f X (y :: Y) N O S Pi r

private theorem sound {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search b z holes f X Y N O S Pi l = true → St P X Y N → False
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
        · have hl : candsA z (opensCons y X (opens X)) y = cands z (y :: X) y := by
            unfold cands
            rw [opens_cons]
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
private theorem chunk_sound {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search b z holes f X Y N (opens X) (succProd X) X.prod (cands z X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

private theorem inert_witness (k : ℕ) (res : k%3=2) :
    ∃ p : ℕ,p.Prime ∧ p∣k ∧ p%3=2 := by
  induction k using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,res⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at res
    by_cases ar : a%3=2
    · obtain ⟨p,hp,div,m⟩ := ha ar
      exact ⟨p,hp,dvd_mul_of_dvd_left div _,m⟩
    · have br : b%3=2 := by
        have h₁ := Nat.mod_lt a (by decide : 0<3)
        have h₂ := Nat.mod_lt b (by decide : 0<3)
        interval_cases (a%3) <;> interval_cases (b%3) <;> simp_all
      obtain ⟨p,hp,div,m⟩ := hb br
      exact ⟨p,hp,dvd_mul_of_dvd_right div _,m⟩

private lemma two_pow_mod_five (k : ℕ) :
    2 ^ (4 * k) % 5 = 1 ∧ 2 ^ (4 * k + 1) % 5 = 2 ∧
      2 ^ (4 * k + 2) % 5 = 4 ∧ 2 ^ (4 * k + 3) % 5 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add]; ring
    have h1 : 2 ^ (4 * (k + 1) + 1) = 16 * 2 ^ (4 * k + 1) := by
      rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega, pow_add]; ring
    have h2 : 2 ^ (4 * (k + 1) + 2) = 16 * 2 ^ (4 * k + 2) := by
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]; ring
    have h3 : 2 ^ (4 * (k + 1) + 3) = 16 * 2 ^ (4 * k + 3) := by
      rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add]; ring
    omega

private lemma five_dvd_two_pow_add_one_iff (a : ℕ) : 5 ∣ 2 ^ a + 1 ↔ a % 4 = 2 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h := two_pow_mod_five (a / 4)
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · have heq : a = 4 * (a / 4) := by omega
    rw [heq]; omega
  · have heq : a = 4 * (a / 4) + 1 := by omega
    rw [heq]; omega
  · have heq : a = 4 * (a / 4) + 2 := by omega
    rw [heq]; omega
  · have heq : a = 4 * (a / 4) + 3 := by omega
    rw [heq]; omega


private theorem eleven_only {e : ℕ} : ∀ c : ℕ, c.Prime → c ∣ 11^e → c ∈ ({11} : Finset ℕ) :=
  fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))

private theorem binary_of_five {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P, p) (hm : 64 ≤ m) (h5 : 5 ∈ P) : 5 ∣ 2^m+1 := by
  obtain ⟨_, binary, unique, reserve, _, _, _, _⟩ := facts hP eleven_only E
  by_cases hev : Even m
  · obtain ⟨t,ht⟩ := hev
    have eq : m = 2*t := by omega
    have res : (1+2^m)%3 = 2 := by rw [eq,pow_mul]; norm_num [Nat.add_mod,Nat.pow_mod]
    obtain ⟨x,hx,dx,rx⟩ := inert_witness _ res
    have nx2 : x ≠ 2 := by
      intro ex
      subst x
      have d := dvd_pow_self 2 (by omega : m ≠ 0)
      omega
    have nx11 : x ≠ 11 := fun ex => Core11.eleven_not_seed ⟨t,ht⟩ (ex ▸ dx)
    have xp := binary x hx nx2 (by simpa using nx11) (by simpa only [add_comm 1] using dx)
    have eq5 : x = 5 := unique 3 (by norm_num) (by decide) (by decide) x xp 5 h5 (by omega) (by decide)
    simpa only [eq5,add_comm 1] using dx
  · have hodd : m % 2 = 1 := by rw [Nat.even_iff] at hev; omega
    have hthree : 3 ∣ 1+2^m := (by decide : 3 ∣ 1+2^1).trans (one_add_pow_dvd_of_odd_mul (e0 := 1) hodd)
    exact (reserve 3 (by norm_num) (by decide) (by decide) (by simpa only [add_comm 1] using hthree) 5 h5 (by decide)).elim

private theorem setting {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P, p) (hm : 64 ≤ m) (b : ℕ) (hb : b ≤ e) : Ctx b 11 P m (11^e) (1+11^e) := by
  obtain ⟨reach, _, unique, reserve, _, sq, _, _⟩ := facts hP eleven_only E
  refine { hz := by norm_num, hz5 := by decide, hP := hP, E := E,
           hK0 := by positivity, hKK := by omega, hKq := ?_,
           s1 := fun c hc h2 h11 => reach c hc h2 (by simpa using h11),
           s3 := fun c hc h2 h11 => unique c hc h2 (by simpa using h11),
           s6 := fun c hc h2 h11 => sq c hc h2 (by simpa using h11), hc5 := ?_, hm := hm }
  · push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have le := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 11) hb
    nlinarith
  · intro p hp hd
    have h5 := reach 5 (by norm_num) (by decide) (by decide) p hp hd
    exact reserve 5 (by norm_num) (by decide) (by decide) (binary_of_five hP E hm h5) p hp hd
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 24000 in
private theorem prime51329 : Nat.Prime 51329 := by
  apply prime_of_cert 51329 3 [2, 2, 2, 2, 2, 2, 2, 401] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime15361 : Nat.Prime 15361 := by
  apply prime_of_cert 15361 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime29669 : Nat.Prime 29669 := by
  apply prime_of_cert 29669 2 [2, 2, 7417] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime15190529 : Nat.Prime 15190529 := by
  apply prime_of_cert 15190529 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 29669] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime29669
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime17203 : Nat.Prime 17203 := by
  apply prime_of_cert 17203 2 [2, 3, 47, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime1691123713 : Nat.Prime 1691123713 := by
  apply prime_of_cert 1691123713 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17203] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime17203
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime163841 : Nat.Prime 163841 := by
  apply prime_of_cert 163841 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime65537 : Nat.Prime 65537 := by
  apply prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime70254593 : Nat.Prime 70254593 := by
  apply prime_of_cert 70254593 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime53401878529 : Nat.Prime 53401878529 := by
  apply prime_of_cert 53401878529 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1061] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime3221225473 : Nat.Prime 3221225473 := by
  apply prime_of_cert 3221225473 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime3489660929 : Nat.Prime 3489660929 := by
  apply prime_of_cert 3489660929 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 24000 in
private theorem prime9521405624321 : Nat.Prime 9521405624321 := by
  apply prime_of_cert 9521405624321 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 3547] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private def squareMod (b p : ℕ) : ℕ → ℕ
  | 0 => b % p
  | k+1 => let t := squareMod b p k; t*t % p

private theorem squareMod_correct (b p k : ℕ) : (b^(2^k)) % p = squareMod b p k := by
  induction k with
  | zero => simp [squareMod]
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, ih]
    rfl

private theorem component_factor {p k : ℕ} (cert : (1%p + squareMod 11 p k)%p = 0) :
    p ∣ 1 + 11^(2^k) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, squareMod_correct]
  exact cert

private theorem restrictions {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P, p) (h5 : 5 ∈ P) (hm : 64 ≤ m) (good : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^e → q%3=1) :
    (e%4=2 ∨ e%64=0) ∧ (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), e%(2*2^k) ≠ 2^k) := by
  obtain ⟨reach, _, unique, reserve, _, _, fromK, _⟩ := facts hP eleven_only E
  have get (k p : ℕ) (test : (1%p + squareMod 11 p k)%p = 0) (hres : e%(2*2^k)=2^k) :
      p ∣ 1+11^e := (component_factor test).trans (one_add_pow_dvd_of_odd_mul hres)
  have h5b := binary_of_five hP E hm h5
  have no0 : e%(2*2^0) ≠ 2^0 := by
    intro hyp
    have hd := get 0 3 (by decide +kernel) hyp
    exact (by decide : 3%3 ≠ 1) (good 3 (by norm_num) (by decide) hd)
  have no2 : e%(2*2^2) ≠ 2^2 := by
    intro hyp
    have hd := get 2 7321 (by decide +kernel) hyp
    have h0 := fromK 7321 (by norm_num) (by decide) (by decide) hd
    have h1 := reach 523 (by norm_num) (by decide) (by decide) 7321 h0 (by decide)
    have h2 := reach 131 (by norm_num) (by decide) (by decide) 523 h1 (by decide)
    exact (by decide : 131 ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 131 h2 5 h5 (by decide) (by decide))
  have no3 : e%(2*2^3) ≠ 2^3 := by
    intro hyp
    have hd := get 3 17 (by decide +kernel) hyp
    exact (by decide : 17%3 ≠ 1) (good 17 (by norm_num) (by decide) hd)
  have no4 : e%(2*2^4) ≠ 2^4 := by
    intro hyp
    have hd := get 4 51329 (by decide +kernel) hyp
    exact (by decide : 51329%3 ≠ 1) (good 51329 prime51329 (by decide) hd)
  have no5 : e%(2*2^5) ≠ 2^5 := by
    intro hyp
    have hd := get 5 257 (by decide +kernel) hyp
    exact (by decide : 257%3 ≠ 1) (good 257 (by norm_num) (by decide) hd)
  have no7 : e%(2*2^7) ≠ 2^7 := by
    intro hyp
    have hd := get 7 15361 (by decide +kernel) hyp
    have h0 := fromK 15361 prime15361 (by decide) (by decide) hd
    have h1 := reach 7681 (by norm_num) (by decide) (by decide) 15361 h0 (by decide)
    have h2 := reach 23 (by norm_num) (by decide) (by decide) 7681 h1 (by decide)
    exact (by decide : 23 ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 23 h2 5 h5 (by decide) (by decide))
  have no8 : e%(2*2^8) ≠ 2^8 := by
    intro hyp
    have hd := get 8 15190529 (by decide +kernel) hyp
    exact (by decide : 15190529%3 ≠ 1) (good 15190529 prime15190529 (by decide) hd)
  have no11 : e%(2*2^11) ≠ 2^11 := by
    intro hyp
    have hd := get 11 1691123713 (by decide +kernel) hyp
    have h0 := fromK 1691123713 prime1691123713 (by decide) (by decide) hd
    have h1 := reach 23 (by norm_num) (by decide) (by decide) 1691123713 h0 (by decide)
    exact (by decide : 23 ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 23 h1 5 h5 (by decide) (by decide))
  have no14 : e%(2*2^14) ≠ 2^14 := by
    intro hyp
    have hd := get 14 163841 (by decide +kernel) hyp
    exact (by decide : 163841%3 ≠ 1) (good 163841 prime163841 (by decide) hd)
  have no15 : e%(2*2^15) ≠ 2^15 := by
    intro hyp
    have hd := get 15 65537 (by decide +kernel) hyp
    exact (by decide : 65537%3 ≠ 1) (good 65537 prime65537 (by decide) hd)
  have no19 : e%(2*2^19) ≠ 2^19 := by
    intro hyp
    have hd := get 19 70254593 (by decide +kernel) hyp
    exact (by decide : 70254593%3 ≠ 1) (good 70254593 prime70254593 (by decide) hd)
  have no23 : e%(2*2^23) ≠ 2^23 := by
    intro hyp
    have hd := get 23 53401878529 (by decide +kernel) hyp
    have h0 := fromK 53401878529 prime53401878529 (by decide) (by decide) hd
    exact reserve 5 (by norm_num) (by decide) (by decide) h5b 53401878529 h0 (by decide)
  have no24 : e%(2*2^24) ≠ 2^24 := by
    intro hyp
    have hd := get 24 3221225473 (by decide +kernel) hyp
    have h0 := fromK 3221225473 prime3221225473 (by decide) (by decide) hd
    have h1 := reach 79 (by norm_num) (by decide) (by decide) 3221225473 h0 (by decide)
    exact reserve 5 (by norm_num) (by decide) (by decide) h5b 79 h1 (by decide)
  have no27 : e%(2*2^27) ≠ 2^27 := by
    intro hyp
    have hd := get 27 3489660929 (by decide +kernel) hyp
    exact (by decide : 3489660929%3 ≠ 1) (good 3489660929 prime3489660929 (by decide) hd)
  have no28 : e%(2*2^28) ≠ 2^28 := by
    intro hyp
    have hd := get 28 9521405624321 (by decide +kernel) hyp
    exact (by decide : 9521405624321%3 ≠ 1) (good 9521405624321 prime9521405624321 (by decide) hd)
  constructor
  · clear * - no0 no2 no3 no4 no5
    omega
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem binary_sieve {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P, p) (hm : 64 ≤ m) (h5 : 5 ∈ P) (h4 : m%4=2) :
    ∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ m := by
  obtain ⟨_,binary,unique,reserve,_,_,_,_⟩ := facts hP eleven_only E
  have five := binary_of_five hP E hm h5
  have block (d q : ℕ) (hq : q.Prime) (h2 : q≠2) (h11 : q≠11) (neq : q≠5)
      (hf : q ∣ 1+2^(2*d)) (bad : 3∣q+1 ∨ 5∣q+1) (hr : m%(2*(2*d))=2*d) : False := by
    have hqB := hf.trans (one_add_pow_dvd_of_odd_mul hr)
    have hp := binary q hq h2 (by simpa using h11) (by simpa only [add_comm 1] using hqB)
    rcases bad with h3 | h5q
    · exact neq (unique 3 (by norm_num) (by decide) (by decide) q hp 5 h5 h3 (by decide))
    · exact reserve 5 (by norm_num) (by decide) (by decide) five q hp h5q
  intro d hd hdv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block 5 41 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 7 29 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 13 53 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 17 137 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 19 229 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 23 1013 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 31 8681 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 37 149 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 41 10169 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 43 173 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 47 3761 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 59 1181 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 61 1709 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 67 269 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 71 569 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 73 293 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)
  · exact block 79 317 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by omega)


private theorem no_three {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P, p) (hm4 : m%4=2) (h : 13 ∉ P ∨ 103 ∈ P) : ¬ 3 ∣ m := by
  intro hd
  have hr : m%(2*6)=6 := by omega
  have h13 : 13 ∣ 1+2^m := (by decide : 13 ∣ 1+2^6).trans (one_add_pow_dvd_of_odd_mul hr)
  have h13b : 13 ∣ 2^m+1 := by simpa only [add_comm 1] using h13
  obtain ⟨_,binary,_,reserve,_,_,_,_⟩ := facts hP eleven_only E
  rcases h with hno | h103
  · exact hno (binary 13 (by norm_num) (by decide) (by decide) h13b)
  · exact reserve 13 (by norm_num) (by decide) (by decide) h13b 103 h103 (by decide)

set_option maxHeartbeats 0 in
private theorem cut0 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 2 11 P m K K') : St P [] [11, 5] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut1 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 2 11 P m K K') : St P [3, 5] [11, 7] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut2 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7] [11, 13, 43] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut3 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 13, 43] [11] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut4 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 13, 103, 127] [11] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut5 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 13] [11, 103, 127] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut6 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 13, 31] [11] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut7 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 43] [11, 31] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut8 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 43] [11, 61] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut9 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 43] [11, 127] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut10 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 6 11 P m K K') : St P [3, 5, 7, 43] [11, 241] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut11 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 64 11 P m K K') : St P [3, 5, 7, 13, 103] [11, 241] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut12 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 64 11 P m K K') : St P [3, 5, 7, 13, 103] [11, 967] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut13 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 64 11 P m K K') : St P [3, 5, 7, 13, 127] [11, 241] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut14 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 64 11 P m K K') : St P [3, 5, 7, 13, 127] [11, 967] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut15 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 64 11 P m K K') : St P [3, 5, 7, 13, 103, 241, 967] [11, 1933] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 72 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut16 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 64 11 P m K K') : St P [3, 5, 7, 13, 103, 241, 967] [11, 8191] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 72 _ _ 3 (by decide)
  decide +kernel

/-- Remaining configuration with 13 and 103 among the simple primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^n.factorization 11 → q%3=1) → (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), n.factorization 11 % (2*2^k) ≠ 2^k) →
    (∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 11 % 64 = 0 →
    ¬ 3 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 103 ∣ n → 241 ∣ n → 967 ∣ n → ¬ 31 ∣ n → ¬ 43 ∣ n → ¬ 127 ∣ n → 1933 ∣ n → 8191 ∣ n → padicValNat 2 n ≤ A

/-- Remaining configuration with 13 and 127 among the simple primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^n.factorization 11 → q%3=1) → (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), n.factorization 11 % (2*2^k) ≠ 2^k) →
    (∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 11 % 64 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 127 ∣ n → 241 ∣ n → 967 ∣ n → ¬ 31 ∣ n → ¬ 43 ∣ n → ¬ 103 ∣ n → padicValNat 2 n ≤ A

/-- Remaining configuration with 31 and 43 among the simple primes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^n.factorization 11 → q%3=1) → (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), n.factorization 11 % (2*2^k) ≠ 2^k) →
    (∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    6 ≤ n.factorization 11 → (n.factorization 11 % 4 = 2 ∨ n.factorization 11 % 64 = 0) →
    ¬ 3 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 31 ∣ n → 43 ∣ n → 61 ∣ n → 127 ∣ n → 241 ∣ n → ¬ 13 ∣ n → padicValNat 2 n ≤ A

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max 63 (max A (max B D)), ?_⟩
  intro n h z hz hs _ _ _ _ _ _ h20 h28 _ _ _ _ good nspecial
  have eq : z = 11 := Finset.mem_singleton.mp hz
  subst z
  specialize h28 (by decide)
  by_cases hm : 64 ≤ padicValNat 2 n
  swap
  · omega
  obtain ⟨hzn,hsimp⟩ := simple_of_unique_repeated h.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  have iffP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 11) : p ∈ P ↔ p ∣ n := by
    simp [P,Finset.mem_erase,h2,hz,Nat.mem_primeFactors,hp,h.2.ne']
  have zP : 11 ∉ P := by simp [P]
  have below (p : ℕ) (hp : p ∈ P) : ¬ p < 3 := by
    have hl := (hP p hp).1.two_le
    have hn := (hP p hp).2
    omega
  have state (X Y : List ℕ) (i : ∀ x ∈ X, x ∈ P) (nd : X.Nodup) (a : ∀ y ∈ Y, y ∉ P) : St P X Y 3 :=
    ⟨i,nd,a,fun p hp hlt => (below p hp hlt).elim⟩
  have two : 2 ≤ n.factorization 11 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 11)
      h.2.ne').mp ((hs 11).2 rfl).2.2
  have C2 := setting hP E hm 2 two
  have h5P : 5 ∈ P := by
    by_contra missing
    apply cut0 C2
    apply state _ _ _ (by decide) _
    · simp
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> assumption
  have h3P := C2.s1 3 (by norm_num) (by decide) (by decide) 5 h5P (by decide)
  have h7P : 7 ∈ P := by
    by_contra missing
    apply cut1 C2
    apply state _ _ _ (by decide) _
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> assumption
  have hm4 := (five_dvd_two_pow_add_one_iff _).mp (binary_of_five hP E hm h5P)
  have sieve := binary_sieve hP E hm h5P hm4
  have heven : Even (padicValNat 2 n) := Nat.even_iff.mpr (by omega)
  have h5 := (iffP 5 (by norm_num) (by decide) (by decide)).mp h5P
  have ne2 : n.factorization 11 ≠ 2 := fun eq => nspecial ⟨eq,heven,h5⟩
  obtain ⟨ex,high⟩ := restrictions hP E h5P hm good
  have six : 6 ≤ n.factorization 11 := by rcases ex with a | a <;> omega
  have C6 := setting hP E hm 6 six
  have both : 13 ∈ P ∨ 43 ∈ P := by
    by_contra hh
    push_neg at hh
    obtain ⟨hx,hy⟩ := hh
    apply cut2 C6
    apply state _ _ _ (by decide) _
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  rcases both with h13P | h43P
  · have n43P : 43 ∉ P := by
      intro added
      apply cut3 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl <;> assumption
    have n31P : 31 ∉ P := by
      intro added
      apply cut6 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl <;> assumption
    have he64 : n.factorization 11 % 64 = 0 := ex.resolve_left (by
      intro hh
      have hd : 61 ∣ 1+11^n.factorization 11 :=
        (by decide : 61 ∣ 1+11^2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) hh)
      obtain ⟨_,_,_,_,_,_,fromK,_⟩ := facts hP eleven_only E
      have q := fromK 61 (by norm_num) (by decide) (by decide) hd
      exact n31P (C6.s1 31 (by norm_num) (by decide) (by decide) 61 q (by decide)))
    have C64 := setting hP E hm 64 (show 64 ≤ n.factorization 11 by omega)
    have either : 103 ∈ P ∨ 127 ∈ P := by
      by_contra hh
      push_neg at hh
      obtain ⟨hx,hy⟩ := hh
      apply cut5 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl <;> assumption
    rcases either with h103P | h127P
    · have n127P : 127 ∉ P := by
        intro added
        apply cut4 C6
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl <;> assumption
      have h241P : 241 ∈ P := by
        by_contra missing
        apply cut11 C64
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> assumption
      have h967P : 967 ∈ P := by
        by_contra missing
        apply cut12 C64
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> assumption
      have h1933P : 1933 ∈ P := by
        by_contra missing
        apply cut15 C64
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> assumption
      have h8191P : 8191 ∈ P := by
        by_contra missing
        apply cut16 C64
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> assumption
      have bound := hA n h hs hm hm4 h20 h28 good high sieve he64 (no_three hP E hm4 (Or.inr h103P))
      have hb := bound ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) ((iffP 5 (by norm_num) (by decide) (by decide)).mp h5P) ((iffP 7 (by norm_num) (by decide) (by decide)).mp h7P) ((iffP 13 (by norm_num) (by decide) (by decide)).mp h13P) ((iffP 103 (by norm_num) (by decide) (by decide)).mp h103P) ((iffP 241 (by norm_num) (by decide) (by decide)).mp h241P) ((iffP 967 (by norm_num) (by decide) (by decide)).mp h967P) ((iffP 31 (by norm_num) (by decide) (by decide)).not.mp n31P) ((iffP 43 (by norm_num) (by decide) (by decide)).not.mp n43P) ((iffP 127 (by norm_num) (by decide) (by decide)).not.mp n127P) ((iffP 1933 (by norm_num) (by decide) (by decide)).mp h1933P) ((iffP 8191 (by norm_num) (by decide) (by decide)).mp h8191P)
      omega
    · have n103P : 103 ∉ P := by
        intro added
        apply cut4 C6
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl <;> assumption
      have h241P : 241 ∈ P := by
        by_contra missing
        apply cut13 C64
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> assumption
      have h967P : 967 ∈ P := by
        by_contra missing
        apply cut14 C64
        apply state _ _ _ (by decide) _
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hh
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> assumption
      have bound := hB n h hs hm hm4 h20 h28 good high sieve he64
      have hb := bound ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) ((iffP 5 (by norm_num) (by decide) (by decide)).mp h5P) ((iffP 7 (by norm_num) (by decide) (by decide)).mp h7P) ((iffP 13 (by norm_num) (by decide) (by decide)).mp h13P) ((iffP 127 (by norm_num) (by decide) (by decide)).mp h127P) ((iffP 241 (by norm_num) (by decide) (by decide)).mp h241P) ((iffP 967 (by norm_num) (by decide) (by decide)).mp h967P) ((iffP 31 (by norm_num) (by decide) (by decide)).not.mp n31P) ((iffP 43 (by norm_num) (by decide) (by decide)).not.mp n43P) ((iffP 103 (by norm_num) (by decide) (by decide)).not.mp n103P)
      omega
  · have n13P : 13 ∉ P := by
      intro added
      apply cut3 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl <;> assumption
    have h31P : 31 ∈ P := by
      by_contra missing
      apply cut7 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> assumption
    have h61P : 61 ∈ P := by
      by_contra missing
      apply cut8 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> assumption
    have h127P : 127 ∈ P := by
      by_contra missing
      apply cut9 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> assumption
    have h241P : 241 ∈ P := by
      by_contra missing
      apply cut10 C6
      apply state _ _ _ (by decide) _
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl <;> assumption
      · intro p hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> assumption
    have bound := hD n h hs hm hm4 h20 h28 good high sieve six ex (no_three hP E hm4 (Or.inl n13P))
    have hb := bound ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) ((iffP 5 (by norm_num) (by decide) (by decide)).mp h5P) ((iffP 7 (by norm_num) (by decide) (by decide)).mp h7P) ((iffP 31 (by norm_num) (by decide) (by decide)).mp h31P) ((iffP 43 (by norm_num) (by decide) (by decide)).mp h43P) ((iffP 61 (by norm_num) (by decide) (by decide)).mp h61P) ((iffP 127 (by norm_num) (by decide) (by decide)).mp h127P) ((iffP 241 (by norm_num) (by decide) (by decide)).mp h241P) ((iffP 13 (by norm_num) (by decide) (by decide)).not.mp n13P)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1
