import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1

/-! Exceptional single repeated odd primes in the 1-modulo-3 component family. The exact window verifier is adapted from the merged finite-window proofs. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H1_R1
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

/-- A prime larger than 200 is coprime to 200 factorial. The numeral avoids
re-evaluating the product inside the finite search. -/
private def fac200 : ℕ := 788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000

private def comp (v : ℕ) : Bool :=
  if v ≤ 200 then !(decide v.Prime) else Nat.blt 1 (Nat.gcd v fac200)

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
private def minimum (z : ℕ) : ℕ := if z=7 then 6 else if z=31 then 10 else 64

private def lowOkA (b z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ (minimum z) + 1) * (z ^ b + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ (minimum z) * z ^ b * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))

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
  hm : (minimum z) ≤ m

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

private theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  by_cases small : p ≤ 200
  · simp [comp,small,hp]
  · have eq : fac200 = Nat.factorial 200 := by decide +kernel
    have cop := (hp.coprime_factorial_of_lt (by omega : 200 < p)).gcd_eq_one
    simp [comp,small,eq,cop] <;> decide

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
    (h : (2 ^ (minimum z) + 1) * (z ^ b + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ (minimum z) * z ^ b * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ (minimum z)) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((S : ℚ) / Pi) *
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
  have e : (1 + 1 / (2 : ℚ) ^ (minimum z)) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ (minimum z) + 1) * ((z : ℚ) ^ b + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ (minimum z) * (z : ℚ) ^ b * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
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
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ (minimum z) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ (minimum z)) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ (minimum z)) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ (minimum z)) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((succProd X : ℚ) / (X.prod : ℚ) *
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


private theorem only_z {z e : ℕ} (hz : z.Prime) : ∀ c : ℕ, c.Prime → c ∣ z^e → c ∈ ({z} : Finset ℕ) :=
  fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))

private theorem binary_seventeen {m : ℕ} (hd : 17 ∣ 2^m+1) : m%8 = 4 := by
  have eq : 2^m % 17 = 2^(m%8) % 17 := by
    calc 2^m % 17 = (2^(m%8)*(2^8)^(m/8)) % 17 := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
         _ = 2^(m%8) % 17 := by norm_num [Nat.mul_mod,Nat.pow_mod]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,eq] at hd
  have lt := Nat.mod_lt m (by decide : 0<8)
  interval_cases h : m%8 <;> simp_all

private theorem setting {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(m+1)*z^e*∏ p ∈ P, p) (hz : z.Prime) (hz5 : 5 ≤ z) (hm : (minimum z) ≤ m) (b : ℕ) (hb : b ≤ e)
    (res : ∀ p ∈ P, ¬ 5 ∣ p+1) : Ctx b z P m (z^e) (1+z^e) := by
  obtain ⟨reach,_,unique,_,_,sq,_,_⟩ := facts hP (only_z hz) E
  refine { hz := hz, hz5 := hz5, hP := hP, E := E, hK0 := by positivity, hKK := by omega,
           hKq := ?_, s1 := fun c hc h2 hcz => reach c hc h2 (by simpa using hcz),
           s3 := fun c hc h2 hcz => unique c hc h2 (by simpa using hcz),
           s6 := fun c hc h2 hcz => sq c hc h2 (by simpa using hcz), hc5 := res, hm := hm }
  have lo : (1:ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have pos : (0:ℚ) < z := by linarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have le := pow_le_pow_right₀ lo hb
  nlinarith

private theorem binary_supplier {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(m+1)*z^e*∏ p ∈ P, p) (hz : z.Prime) (hz7 : 7 ≤ z) (hzclass : z%3=1 ∨ z=17)
    (hm : (minimum z) ≤ m) {c : ℕ} (hc : c=5 ∨ c=11) (hCP : c ∈ P) :
    (c=5 ∧ 5 ∣ 2^m+1) ∨ (z=17 ∧ m%8=4) := by
  obtain ⟨_,binary,unique,reserve,_,_,_,_⟩ := facts hP (only_z hz) E
  have nz3 : 3 ∉ ({z} : Finset ℕ) := by simpa using (show 3 ≠ z by omega)
  have hc3 : 3 ∣ c+1 := by rcases hc with rfl | rfl <;> decide
  by_cases hev : Even m
  · obtain ⟨t,ht⟩ := hev
    have eq : m=2*t := by omega
    have res : (1+2^m)%3=2 := by rw [eq,pow_mul]; norm_num [Nat.add_mod,Nat.pow_mod]
    obtain ⟨x,hx,dx,rx⟩ := inert_witness _ res
    have dx' : x ∣ 2^m+1 := by simpa only [add_comm 1] using dx
    by_cases xz : x=z
    · subst x
      have eq17 : z=17 := hzclass.resolve_left (by omega)
      subst z
      exact Or.inr ⟨rfl,binary_seventeen dx'⟩
    · have x2 : x≠2 := by
        rintro rfl
        have positive : 0 < minimum z := by unfold minimum; split <;> first | decide | split <;> decide
        have d := dvd_pow_self 2 (by omega : m≠0)
        omega
      have xp := binary x hx x2 (by simpa using xz) dx'
      have xc : x=c := unique 3 (by norm_num) (by decide) nz3 x xp c hCP (by omega) hc3
      subst x
      rcases hc with rfl | rfl
      · exact Or.inl ⟨rfl,dx'⟩
      · exact (Core11.eleven_not_seed ⟨t,ht⟩ dx).elim
  · have hodd : m%2=1 := by rw [Nat.even_iff] at hev; omega
    have hD : 3 ∣ 1+2^m := (by decide : 3 ∣ 1+2^1).trans (one_add_pow_dvd_of_odd_mul (e0 := 1) hodd)
    exact (reserve 3 (by norm_num) (by decide) nz3 (by simpa only [add_comm 1] using hD) c hCP hc3).elim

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

set_option maxRecDepth 18000 in
private theorem pr41761 : Nat.Prime 41761 := by
  apply prime_of_cert 41761 19 [2, 2, 2, 2, 2, 3, 3, 5, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 18000 in
private theorem pr18913 : Nat.Prime 18913 := by
  apply prime_of_cert 18913 7 [2, 2, 2, 2, 2, 3, 197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 18000 in
private theorem pr138497 : Nat.Prime 138497 := by
  apply prime_of_cert 138497 3 [2, 2, 2, 2, 2, 2, 2, 2, 541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 18000 in
private theorem pr563377 : Nat.Prime 563377 := by
  apply prime_of_cert 563377 15 [2, 2, 2, 2, 3, 11, 11, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 18000 in
private theorem pr151681 : Nat.Prime 151681 := by
  apply prime_of_cert 151681 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 18000 in
private theorem pr36097 : Nat.Prime 36097 := by
  apply prime_of_cert 36097 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 18000 in
private theorem pr18049 : Nat.Prime 18049 := by
  apply prime_of_cert 18049 13 [2, 2, 2, 2, 2, 2, 2, 3, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem val17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(m+1)*17^e*∏ p ∈ P, p) (good : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+17^e → q%3=1) :
    (4 ≤ e ∨ e=0) ∧ e%128=0 := by
  obtain ⟨reach,_,unique,_,_,square,fromK,_⟩ := facts hP (only_z (by norm_num : Nat.Prime 17)) E
  have v0 : e%2 ≠ 1 := by
    intro hv
    have hd : 3 ∣ 1+17^e := (by decide +kernel : 3 ∣ 1+17^1).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 3%3 ≠ 1) (good 3 (by norm_num) (by decide) hd)
  have v1 : e%4 ≠ 2 := by
    intro hv
    have hd : 5 ∣ 1+17^e := (by decide +kernel : 5 ∣ 1+17^2).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 5%3 ≠ 1) (good 5 (by norm_num) (by decide) hd)
  have v2 : e%8 ≠ 4 := by
    intro hv
    have hd : 41761 ∣ 1+17^e := (by decide +kernel : 41761 ∣ 1+17^4).trans (one_add_pow_dvd_of_odd_mul hv)
    have h41761P := fromK 41761 pr41761 (by decide) (by decide) hd
    have h19P := reach 19 (by norm_num) (by decide) (by decide) 41761 h41761P (by decide)
    have h157P := reach 157 (by norm_num) (by decide) (by decide) 41761 h41761P (by decide)
    have h79P := reach 79 (by norm_num) (by decide) (by decide) 157 h157P (by decide)
    exact (by decide : 19 ≠ 79) (unique 5 (by norm_num) (by decide) (by decide) 19 h19P 79 h79P (by decide) (by decide))
  have v3 : e%16 ≠ 8 := by
    intro hv
    have hd : 18913 ∣ 1+17^e := (by decide +kernel : 18913 ∣ 1+17^8).trans (one_add_pow_dvd_of_odd_mul hv)
    have h18913P := fromK 18913 pr18913 (by decide) (by decide) hd
    exact square 7 (by norm_num) (by decide) (by decide) 18913 h18913P (by decide)
  have v4 : e%32 ≠ 16 := by
    intro hv
    have hd : 257 ∣ 1+17^e := (by decide +kernel : 257 ∣ 1+17^16).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 257%3 ≠ 1) (good 257 (by norm_num) (by decide) hd)
  have v5 : e%64 ≠ 32 := by
    intro hv
    have hd : 1409 ∣ 1+17^e := (by decide +kernel : 1409 ∣ 1+17^32).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 1409%3 ≠ 1) (good 1409 (by norm_num) (by decide) hd)
  have v6 : e%128 ≠ 64 := by
    intro hv
    have hd : 138497 ∣ 1+17^e := (by decide +kernel : 138497 ∣ 1+17^64).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 138497%3 ≠ 1) (good 138497 pr138497 (by decide) hd)
  constructor
  · clear * - v0 v1
    omega
  · clear * - v0 v1 v2 v3 v4 v5 v6
    omega

private theorem val19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+19^e)*∏ p ∈ P, (p+1) = 2^(m+1)*19^e*∏ p ∈ P, p) (good : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+19^e → q%3=1) :
    (4 ≤ e ∨ e=0) ∧ (5 ∈ P → e%128=0) := by
  obtain ⟨reach,_,unique,_,_,square,fromK,_⟩ := facts hP (only_z (by norm_num : Nat.Prime 19)) E
  have v0 : e%2 ≠ 1 := by
    intro hv
    have hd : 5 ∣ 1+19^e := (by decide +kernel : 5 ∣ 1+19^1).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 5%3 ≠ 1) (good 5 (by norm_num) (by decide) hd)
  have v1 : e%4 ≠ 2 := by
    intro hv
    have hd : 181 ∣ 1+19^e := (by decide +kernel : 181 ∣ 1+19^2).trans (one_add_pow_dvd_of_odd_mul hv)
    have h181P := fromK 181 (by norm_num) (by decide) (by decide) hd
    have h13P := reach 13 (by norm_num) (by decide) (by decide) 181 h181P (by decide)
    exact (by decide : 181 ≠ 13) (unique 7 (by norm_num) (by decide) (by decide) 181 h181P 13 h13P (by decide) (by decide))
  have v2 : e%8 ≠ 4 := by
    intro hv
    have hd : 17 ∣ 1+19^e := (by decide +kernel : 17 ∣ 1+19^4).trans (one_add_pow_dvd_of_odd_mul hv)
    exact (by decide : 17%3 ≠ 1) (good 17 (by norm_num) (by decide) hd)
  have v3 : e%16 ≠ 8 := by
    intro hv
    have hd : 563377 ∣ 1+19^e := (by decide +kernel : 563377 ∣ 1+19^8).trans (one_add_pow_dvd_of_odd_mul hv)
    have h563377P := fromK 563377 pr563377 (by decide) (by decide) hd
    have h2789P := reach 2789 (by norm_num) (by decide) (by decide) 563377 h563377P (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 2789 h2789P (by decide)
  have v4 : e%32 ≠ 16 := by
    intro hv
    have hd : 97 ∣ 1+19^e := (by decide +kernel : 97 ∣ 1+19^16).trans (one_add_pow_dvd_of_odd_mul hv)
    have h97P := fromK 97 (by norm_num) (by decide) (by decide) hd
    exact square 7 (by norm_num) (by decide) (by decide) 97 h97P (by decide)
  have v5 (h5P : 5 ∈ P) : e%64 ≠ 32 := by
    intro hv
    have hd : 151681 ∣ 1+19^e := (by decide +kernel : 151681 ∣ 1+19^32).trans (one_add_pow_dvd_of_odd_mul hv)
    have h151681P := fromK 151681 pr151681 (by decide) (by decide) hd
    have h149P := reach 149 (by norm_num) (by decide) (by decide) 151681 h151681P (by decide)
    exact (by decide : 149 ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 149 h149P 5 h5P (by decide) (by decide))
  have v6 : e%128 ≠ 64 := by
    intro hv
    have hd : 36097 ∣ 1+19^e := (by decide +kernel : 36097 ∣ 1+19^64).trans (one_add_pow_dvd_of_odd_mul hv)
    have h36097P := fromK 36097 pr36097 (by decide) (by decide) hd
    have h18049P := reach 18049 pr18049 (by decide) (by decide) 36097 h36097P (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) 18049 h18049P (by decide)
  constructor
  · clear * - v0 v1
    omega
  · intro h5; specialize v5 h5
    clear * - v0 v1 v2 v3 v4 v5 v6
    omega

private theorem needs_parent {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(m+1)*z^e*∏ p ∈ P, p) (hz : z.Prime) (hz5 : z≠5) (h5 : 5 ∈ P) (hbin : ¬5 ∣ 2^m+1)
    (good : ∀ q : ℕ, q.Prime → q≠2 → q ∣ 1+z^e → q%3=1) :
    ∃ p ∈ P, 5 ∣ p+1 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have d : 5 ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem (fun p : ℕ => p) h5
  have d' := d.mul_left (2^(m+1)*z^e)
  rw [←E] at d'
  rcases hp5.dvd_mul.mp d' with d' | d'
  · rcases hp5.dvd_mul.mp d' with b | k
    · exact (hbin b).elim
    · exact ((by decide : 5%3≠1) (good 5 hp5 (by decide) k)).elim
  · exact (Prime.dvd_finsetProd_iff hp5.prime _).mp d'

set_option maxHeartbeats 0 in
private theorem cut0 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 2 7 P m K K') : St P [] [7, 5] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut1 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 2 31 P m K K') : St P [] [31, 5] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut2 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 4 17 P m K K') : St P [] [17, 5, 11] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut3 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 4 19 P m K K') : St P [] [19, 5, 11] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut4 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 2 7 P m K K') : St P [3, 5] [7] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut5 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 2 31 P m K K') : St P [3, 5] [31] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut6 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 5] [17, 7] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut7 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 5, 7] [17, 13, 31] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut8 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 5, 7, 13, 31] [17] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut9 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 19 P m K K') : St P [3, 5] [19, 7] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut10 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 19 P m K K') : St P [3, 5, 7] [19, 13, 31] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut11 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 19 P m K K') : St P [3, 5, 7, 13, 31] [19] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut12 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 19 P m K K') : St P [3, 5, 7, 13] [19, 31, 127] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut13 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 19 P m K K') : St P [3, 5, 7, 13] [19, 31, 151] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut14 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 11] [17, 5, 7] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut15 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 11] [17, 5, 13] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut16 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 11] [17, 5, 31] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut17 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 11] [17, 5, 43] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 0 in
private theorem cut18 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 17 P m K K') : St P [3, 11] [17, 5, 67] 3 → False := by
  apply chunk_sound C [] (fun _ _ _ h => absurd h List.not_mem_nil) 80 _ _ 3 (by decide)
  decide +kernel

set_option maxHeartbeats 700000 in
/-- If 7 or 31 is the only repeated odd prime of a unitary perfect number, the exponent of 2 lies below the finite-search threshold. -/
private theorem below_minimum {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=z)
    (hzs : z=7 ∨ z=31) : padicValNat 2 n < minimum z := by
  by_contra above
  have hm : minimum z ≤ padicValNat 2 n := by omega
  have zs : z=7 ∨ z=31 := hzs
  have hz : z.Prime := by rcases zs with rfl | rfl <;> norm_num
  have hl : 7≤z := by omega
  have good : z%3=1 ∨ z=17 := by rcases zs with rfl | rfl <;> decide
  obtain ⟨hzdiv,hsimple⟩ := simple_of_unique_repeated h.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzdiv,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({z} : Finset ℕ))
  have hzP : z ∉ P := by simp [P]
  have below (p : ℕ) (hp : p∈P) : ¬p<3 := by
    have l := (hP p hp).1.two_le
    have neq := (hP p hp).2
    omega
  have st (X Y : List ℕ) (i : ∀ x ∈ X, x ∈ P) (nd : X.Nodup) (a : ∀ y ∈ Y, y ∉ P) : St P X Y 3 :=
    ⟨i,nd,a,fun p hp hlt => (below p hp hlt).elim⟩
  have two := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hs z).2 rfl).2.2
  obtain ⟨reach,_,_,reserve,_,_,_,_⟩ := facts hP (only_z hz) E
  have fiveZ : 5 ∉ ({z} : Finset ℕ) := by simpa using (show 5≠z by omega)
  have threeZ : 3 ∉ ({z} : Finset ℕ) := by simpa using (show 3≠z by omega)
  have absent (no5 : 5 ∉ P) (r) (hr : r ∈ P) (dr : 5∣r+1) : False :=
    no5 (reach 5 (by norm_num) (by decide) fiveZ r hr dr)
  have owned (hd : 5 ∣ 2^padicValNat 2 n+1) := reserve 5 (by norm_num) (by decide) fiveZ hd
  have source (h5 : 5∈P) := binary_supplier hP E hz hl good hm (Or.inl rfl : 5=5 ∨ 5=11) h5
  have make (b : ℕ) (hb : b ≤ n.factorization z) (closed : ∀ p ∈ P, ¬5∣p+1) :=
    setting hP E hz (by omega) hm b hb closed
  rcases hzs with rfl | rfl
  · have h5P : 5 ∈ P := by
      by_contra n5
      have C := make 2 two (absent n5)
      apply cut0 C
      apply st _ _ _ (by decide) _
      · simp
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl <;> assumption
    have hb := (source h5P).resolve_right (by omega)
    have h3P := reach 3 (by norm_num) (by decide) threeZ 5 h5P (by decide)
    have C := make 2 two (owned hb.2)
    apply cut4 C
    apply st _ _ _ (by decide) _
    · intro p hmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with rfl | rfl <;> assumption
    · intro p hmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with rfl <;> assumption
  · have h5P : 5 ∈ P := by
      by_contra n5
      have C := make 2 two (absent n5)
      apply cut1 C
      apply st _ _ _ (by decide) _
      · simp
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl <;> assumption
    have hb := (source h5P).resolve_right (by omega)
    have h3P := reach 3 (by norm_num) (by decide) threeZ 5 h5P (by decide)
    have C := make 2 two (owned hb.2)
    apply cut5 C
    apply st _ _ _ (by decide) _
    · intro p hmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with rfl | rfl <;> assumption
    · intro p hmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with rfl <;> assumption
private theorem saturated {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*z^e*(∏ p ∈ P, p)) {T : Finset ℕ} (part : T⊆P)
    (cover : 2^(m+1)*(∏ p ∈ T, p) ≤ (2^m+1)*(∏ p ∈ T, (p+1))) : False := by
  have f := Finset.prod_sdiff part (f:=fun p => p+1)
  have g := Finset.prod_sdiff part (f:=fun p => p)
  rw [←f,←g] at E
  have rem : (∏ p ∈ P \ T, p) ≤ ∏ p ∈ P \ T, (p+1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
  have pt : 0 < ∏ p ∈ T, (p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have pr : 0 < ∏ p ∈ P \ T, (p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have contradiction : 2^(m+1)*z^e*((∏ p ∈ P \ T, p)*(∏ p ∈ T,p)) <
      (2^m+1)*(1+z^e)*((∏ p ∈ P \ T, (p+1))*(∏ p ∈ T,(p+1))) := by
    calc
      _ = z^e*((2^(m+1)*(∏ p ∈ T,p))*(∏ p ∈ P \ T,p)) := by ring
      _ ≤ z^e*(((2^m+1)*(∏ p ∈ T,(p+1)))*(∏ p ∈ P \ T,(p+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul cover rem)
      _ < (1+z^e)*(((2^m+1)*(∏ p ∈ T,(p+1)))*(∏ p ∈ P \ T,(p+1))) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.mul_pos (by positivity) pt) pr)
      _ = _ := by ring
  omega

private theorem small_exclusion {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*z^e*(∏ p ∈ P, p)) (zs : z=7 ∨ z=31) (small : m < minimum z) : False := by
  have hz : z.Prime := by rcases zs with rfl | rfl <;> norm_num
  obtain ⟨reach,bin,unique,res,sqB,sqP,_,_⟩ := facts hP (only_z hz) E
  have b (q : ℕ) (pr : q.Prime) (h2 : q≠2) (hz : q≠z) := bin q pr h2 (by simpa using hz)
  have r (q : ℕ) (pr : q.Prime) (h2 : q≠2) (hz : q≠z) := reach q pr h2 (by simpa using hz)
  have threeZ : 3 ∉ ({z} : Finset ℕ) := by simpa using (show 3≠z by omega)
  have b3 := sqB 3 (by decide) (by decide) threeZ
  have p3 := sqP 3 (by decide) (by decide) threeZ
  have one3 := unique 3 (by decide) (by decide) threeZ
  have reserve3 := res 3 (by decide) (by decide) threeZ
  have upper : m≤9 := by rcases zs with rfl | rfl <;> simp [minimum] at small <;> omega
  interval_cases m
  · exact saturated hP E (T:=∅) (Finset.empty_subset P) (by decide)
  · have h3 := b 3 (by norm_num) (by decide) (by omega) (by decide)
    apply saturated hP E (T:={3}) _ (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl <;> assumption
  · have h5 := b 5 (by norm_num) (by decide) (by omega) (by decide)
    have h3 := r 3 (by norm_num) (by decide) (by omega) 5 h5 (by decide)
    apply saturated hP E (T:={3,5}) _ (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · exact b3 (by decide)
  · have h17 := b 17 (by norm_num) (by decide) (by omega) (by decide)
    exact p3 17 h17 (by decide)
  · have h11 := b 11 (by norm_num) (by decide) (by omega) (by decide)
    exact reserve3 (by decide) 11 h11 (by decide)
  · have h7z : 7 ≠ z := by
      rintro rfl
      norm_num [minimum] at small
    have h5 := b 5 (by norm_num) (by decide) (by omega) (by decide)
    have h13 := b 13 (by norm_num) (by decide) (by omega) (by decide)
    have h3 := r 3 (by norm_num) (by decide) (by omega) 5 h5 (by decide)
    have h7 := r 7 (by norm_num) (by decide) (by omega) 13 h13 (by decide)
    apply saturated hP E (T:={3,5,7,13}) _ (by decide)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have h43 := b 43 (by norm_num) (by decide) (by omega) (by decide)
    have h11 := r 11 (by norm_num) (by decide) (by omega) 43 h43 (by decide)
    exact reserve3 (by decide) 11 h11 (by decide)
  · have h257 := b 257 (by norm_num) (by decide) (by omega) (by decide)
    have h43 := r 43 (by norm_num) (by decide) (by omega) 257 h257 (by decide)
    have h11 := r 11 (by norm_num) (by decide) (by omega) 43 h43 (by decide)
    exact (by decide : 257≠11) (one3 257 h257 11 h11 (by decide) (by decide))
  · exact b3 (by decide)

/-- Neither 7 nor 31 can be the only repeated odd prime of a unitary perfect number. -/
theorem no_sole_repeated_seven_or_thirtyone {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (zs : z=7 ∨ z=31) : False := by
  have low := below_minimum h hs zs
  have hz : z.Prime := by rcases zs with rfl | rfl <;> norm_num
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated h.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hd,h.2.ne'⟩) (by omega) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact small_exclusion hP E zs low

/-- Residual prime configuration 1 for repeated prime 17. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+17^n.factorization 17 → q%3=1) →
    64 ≤ padicValNat 2 n → n.factorization 17 % 128 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 5 ∣ n → 7 ∣ n → (13 ∣ n ∨ 31 ∣ n) → ¬(13 ∣ n ∧ 31 ∣ n) → padicValNat 2 n ≤ A

/-- Residual prime configuration 2 for repeated prime 17. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+17^n.factorization 17 → q%3=1) →
    64 ≤ padicValNat 2 n → n.factorization 17 % 128 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 8 = 4 → 3 ∣ n →
    ((5 ∣ n ∧ ¬11 ∣ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p≠2 ∧ p≠17 ∧ 5 ∣ p+1) ∨
      (¬5 ∣ n ∧ 11 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 67 ∣ n)) → padicValNat 2 n ≤ A

/-- Residual prime configuration 3 for repeated prime 19. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=19) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+19^n.factorization 19 → q%3=1) →
    64 ≤ padicValNat 2 n → n.factorization 19 % 128 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 127 ∣ n → 151 ∣ n → ¬31 ∣ n → padicValNat 2 n ≤ A

/-- Residual prime configuration 4 for repeated prime 19. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=19) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+19^n.factorization 19 → q%3=1) →
    64 ≤ padicValNat 2 n → n.factorization 19 % 128 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 5 ∣ n → 7 ∣ n → 31 ∣ n → ¬13 ∣ n → padicValNat 2 n ≤ A

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩ ⟨F,hF⟩
  refine ⟨max 63 (max A (max B (max D F))),?_⟩
  intro n h z zs hs _ hz7 _ _ _ _ h20 h28 _ _ _ _ good
  by_cases hm : 64 ≤ padicValNat 2 n
  swap
  · omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at zs
  have hz : z.Prime := by rcases zs with rfl | rfl | rfl | rfl <;> norm_num
  have hl : 7 ≤ z := by rcases zs with rfl | rfl | rfl | rfl <;> decide
  have classZ : z%3=1 ∨ z=17 := by rcases zs with rfl | rfl | rfl | rfl <;> decide
  have h28' := h28 (show z ≠ 29 by rcases zs with rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨hzdiv,hsimple⟩ := simple_of_unique_repeated h.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzdiv,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({z} : Finset ℕ))
  have iffP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hzz : p ≠ z) : p ∈ P ↔ p ∣ n := by
    simp [P,Finset.mem_erase,h2,hzz,Nat.mem_primeFactors,hp,h.2.ne']
  have hzP : z ∉ P := by simp [P]
  have below (p : ℕ) (hp : p ∈ P) : ¬ p < 3 := by
    have l := (hP p hp).1.two_le
    have neq := (hP p hp).2
    omega
  have st (X Y : List ℕ) (i : ∀ x ∈ X, x ∈ P) (nd : X.Nodup) (a : ∀ y ∈ Y, y ∉ P) : St P X Y 3 :=
    ⟨i,nd,a,fun p hp hlt => (below p hp hlt).elim⟩
  have two := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hs z).2 rfl).2.2
  obtain ⟨reach,bin,unique,reserve,_,_,_,_⟩ := facts hP (only_z hz) E
  have fiveZ : 5 ∉ ({z} : Finset ℕ) := by simpa using (show 5≠z by omega)
  have threeZ : 3 ∉ ({z} : Finset ℕ) := by simpa using (show 3≠z by omega)
  have absent (no5 : 5 ∉ P) (r) (hr : r ∈ P) (dr : 5∣r+1) : False :=
    no5 (reach 5 (by norm_num) (by decide) fiveZ r hr dr)
  have owned (hd : 5 ∣ 2^padicValNat 2 n+1) := reserve 5 (by norm_num) (by decide) fiveZ hd
  have source (c : ℕ) (hc : c=5 ∨ c=11) (hC : c∈P) := binary_supplier hP E hz hl classZ (by unfold minimum; split <;> first | omega | split <;> omega) hc hC
  have make (b : ℕ) (hb : b ≤ n.factorization z) (closed : ∀ p ∈ P, ¬5∣p+1) :=
    setting hP E hz (by omega) (by unfold minimum; split <;> first | omega | split <;> omega) b hb closed
  have three (c : ℕ) (hc : c∈P) (hD : 3∣c+1) := reach 3 (by norm_num) (by decide) threeZ c hc hD
  rcases zs with rfl | rfl | rfl | rfl
  · exact (no_sole_repeated_seven_or_thirtyone h hs (Or.inl rfl)).elim
  · obtain ⟨lower,extra⟩ := val17 hP E good
    have four : 4 ≤ n.factorization 17 := lower.resolve_right (by omega)
    have cover : 5 ∈ P ∨ 11 ∈ P := by
      by_contra miss
      push_neg at miss
      obtain ⟨n5,n11⟩ := miss
      have C := make 4 four (absent n5)
      apply cut2 C
      apply st _ _ _ (by decide) _
      · simp
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> assumption
    have either : 5 ∣ 2^padicValNat 2 n+1 ∨ (17=17 ∧ padicValNat 2 n%8=4) := by
      rcases cover with h5 | h11
      · exact (source 5 (Or.inl rfl) h5).imp And.right id
      · exact Or.inr ((source 11 (Or.inr rfl) h11).resolve_left (by omega))
    rcases either with binary5 | ⟨_,hm8⟩
    · have h5P := bin 5 (by norm_num) (by decide) fiveZ binary5
      have h3P := three 5 h5P (by decide)
      have hm4 := (five_dvd_two_pow_add_one_iff _).mp binary5
      have e128 := extra
      have C := make 8 (show 8 ≤ n.factorization 17 by omega) (owned binary5)
      have h7P : 7 ∈ P := by
        by_contra miss
        apply cut6 C
        apply st _ _ _ (by decide) _
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl <;> assumption
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl <;> assumption
      have someP : 13 ∈ P ∨ 31 ∈ P := by
        by_contra fail
        push_neg at fail
        obtain ⟨n13P,n31P⟩ := fail
        exact cut7 C (st _ _ (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption) (by decide) (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption))
      have apart : ¬(13 ∈ P ∧ 31 ∈ P) := by
        rintro ⟨h13P,h31P⟩
        exact cut8 C (st _ _ (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide) (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl <;> assumption))
      have i13 := iffP 13 (by decide) (by decide) (by decide)
      have i31 := iffP 31 (by decide) (by decide) (by decide)
      have fin := hA n h hs good hm e128 h20 h28' hm4
        ((iffP 3 (by decide) (by decide) (by decide)).mp h3P)
        ((iffP 5 (by decide) (by decide) (by decide)).mp h5P)
        ((iffP 7 (by decide) (by decide) (by decide)).mp h7P)
        (someP.imp i13.mp i31.mp) (fun h => apart ⟨i13.mpr h.1,i31.mpr h.2⟩)
      omega
    · have e128 := extra
      have no5b : ¬ 5 ∣ 2^padicValNat 2 n+1 := fun d => by
        have := (five_dvd_two_pow_add_one_iff _).mp d
        omega
      have only (h5P : 5∈P) (h11P : 11∈P) : False :=
        (by decide : (5:ℕ) ≠ 11) (unique 3 (by norm_num) (by decide) threeZ 5 h5P 11 h11P (by decide) (by decide))
      rcases cover with h5P | h11P
      · have n11P := only h5P
        have h3P := three 5 h5P (by decide)
        obtain ⟨r,hr,hd⟩ := needs_parent hP E (by norm_num : Nat.Prime 17) (by decide) h5P no5b good
        have hr17 : r≠17 := fun eq => hzP (eq ▸ hr)
        have hrp := hP r hr
        have hrd := (iffP r hrp.1 hrp.2 hr17).mp hr
        have fin := hB n h hs good hm e128 h20 h28' hm8 ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) (Or.inl ⟨((iffP 5 (by norm_num) (by decide) (by decide)).mp h5P),((iffP 11 (by norm_num) (by decide) (by decide)).not.mp n11P),r,hrp.1,hrd,hrp.2,hr17,hd⟩)
        omega
      · have n5P : 5∉P := fun hp => only hp h11P
        have h3P := three 11 h11P (by decide)
        have C := make 8 (show 8 ≤ n.factorization 17 by omega) (absent n5P)
        have h7P : 7 ∈ P := by
          by_contra miss
          apply cut14 C
          apply st _ _ _ (by decide) _
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl <;> assumption
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl | rfl <;> assumption
        have h13P : 13 ∈ P := by
          by_contra miss
          apply cut15 C
          apply st _ _ _ (by decide) _
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl <;> assumption
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl | rfl <;> assumption
        have h31P : 31 ∈ P := by
          by_contra miss
          apply cut16 C
          apply st _ _ _ (by decide) _
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl <;> assumption
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl | rfl <;> assumption
        have h43P : 43 ∈ P := by
          by_contra miss
          apply cut17 C
          apply st _ _ _ (by decide) _
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl <;> assumption
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl | rfl <;> assumption
        have h67P : 67 ∈ P := by
          by_contra miss
          apply cut18 C
          apply st _ _ _ (by decide) _
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl <;> assumption
          · intro p hmem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
            rcases hmem with rfl | rfl | rfl <;> assumption
        have fin := hB n h hs good hm e128 h20 h28' hm8 ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) (Or.inr ⟨((iffP 5 (by norm_num) (by decide) (by decide)).not.mp n5P),((iffP 11 (by norm_num) (by decide) (by decide)).mp h11P),((iffP 7 (by norm_num) (by decide) (by decide)).mp h7P),((iffP 13 (by norm_num) (by decide) (by decide)).mp h13P),((iffP 31 (by norm_num) (by decide) (by decide)).mp h31P),((iffP 43 (by norm_num) (by decide) (by decide)).mp h43P),((iffP 67 (by norm_num) (by decide) (by decide)).mp h67P)⟩)
        omega
  · obtain ⟨lower,extra⟩ := val19 hP E good
    have four : 4 ≤ n.factorization 19 := lower.resolve_right (by omega)
    have cover : 5 ∈ P ∨ 11 ∈ P := by
      by_contra miss
      push_neg at miss
      obtain ⟨n5,n11⟩ := miss
      have C := make 4 four (absent n5)
      apply cut3 C
      apply st _ _ _ (by decide) _
      · simp
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> assumption
    have either : 5 ∣ 2^padicValNat 2 n+1 ∨ (19=17 ∧ padicValNat 2 n%8=4) := by
      rcases cover with h5 | h11
      · exact (source 5 (Or.inl rfl) h5).imp And.right id
      · exact Or.inr ((source 11 (Or.inr rfl) h11).resolve_left (by omega))
    have binary5 := either.resolve_right (by omega)
    have h5P := bin 5 (by norm_num) (by decide) fiveZ binary5
    have h3P := three 5 h5P (by decide)
    have hm4 := (five_dvd_two_pow_add_one_iff _).mp binary5
    have e128 := extra h5P
    have C := make 8 (show 8 ≤ n.factorization 19 by omega) (owned binary5)
    have h7P : 7 ∈ P := by
      by_contra miss
      apply cut9 C
      apply st _ _ _ (by decide) _
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl <;> assumption
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl <;> assumption
    have both : 13 ∈ P ∨ 31 ∈ P := by
      by_contra miss
      push_neg at miss
      obtain ⟨nx,ny⟩ := miss
      apply cut10 C
      apply st _ _ _ (by decide) _
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> assumption
      · intro p hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> assumption
    rcases both with h13P | h31P
    · have n31P : 31 ∉ P := by
        intro included
        apply cut11 C
        apply st _ _ _ (by decide) _
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl <;> assumption
      have h127P : 127 ∈ P := by
        by_contra miss
        apply cut12 C
        apply st _ _ _ (by decide) _
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> assumption
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl <;> assumption
      have h151P : 151 ∈ P := by
        by_contra miss
        apply cut13 C
        apply st _ _ _ (by decide) _
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> assumption
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl <;> assumption
      have fin := hD n h hs good hm e128 h20 h28' hm4 ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) ((iffP 5 (by norm_num) (by decide) (by decide)).mp h5P) ((iffP 7 (by norm_num) (by decide) (by decide)).mp h7P) ((iffP 13 (by norm_num) (by decide) (by decide)).mp h13P) ((iffP 127 (by norm_num) (by decide) (by decide)).mp h127P) ((iffP 151 (by norm_num) (by decide) (by decide)).mp h151P) ((iffP 31 (by norm_num) (by decide) (by decide)).not.mp n31P)
      omega
    · have n13P : 13 ∉ P := by
        intro included
        apply cut11 C
        apply st _ _ _ (by decide) _
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro p hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl <;> assumption
      have fin := hF n h hs good hm e128 h20 h28' hm4 ((iffP 3 (by norm_num) (by decide) (by decide)).mp h3P) ((iffP 5 (by norm_num) (by decide) (by decide)).mp h5P) ((iffP 7 (by norm_num) (by decide) (by decide)).mp h7P) ((iffP 31 (by norm_num) (by decide) (by decide)).mp h31P) ((iffP 13 (by norm_num) (by decide) (by decide)).not.mp n13P)
      omega
  · exact (no_sole_repeated_seven_or_thirtyone h hs (Or.inr rfl)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H1_R1
