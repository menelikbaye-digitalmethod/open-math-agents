import OMAReductions.R_oeis_a329230_R1_H1_R1

/-!
The already merged prime reduction leaves primes in residue class seven
modulo eight with two possible positions after jump 23. In the second
branch, replay the forced walk over all relevant primes through 20,000.
Euler's criterion is evaluated with binary modular exponentiation, and
every replay ends by the 27th jump.
-/

namespace OMA.R_oeis_a329230_R1_H1_R1_H2_R1

private def Tail (p : ℕ) (f : ℕ → ZMod p) : Prop :=
  f 0 = 0 ∧
    (∀ i j : ℕ, i < j → j ≤ p / 2 → f i ≠ f j) ∧
    (∀ j : ℕ, 0 < j → j ≤ p / 2 → ¬ IsSquare (f j)) ∧
    ∀ j : ℕ, j + 1 ≤ p / 2 →
      let r := f j + 4 * (2 * (j : ZMod p) + 1)
      let l := f j - 4 * (2 * (j : ZMod p) + 1)
      (f (j + 1) = r ∨ f (j + 1) = l) ∧
      ((¬ IsSquare r ∧ (∀ i ≤ j, f i ≠ r)) → f (j + 1) = r)

private def scaled (p : ℕ) (v : ℤ) : ZMod p := 4 * (v : ZMod p)

private def Follows {p : ℕ} (f : ℕ → ZMod p) (s : List ℤ) : Prop :=
  ∀ i (hi : i < s.length), f i = scaled p s[i]

private theorem starts {p : ℕ} {f : ℕ → ZMod p} (hf : Tail p f) : Follows f [0] := by
  intro i hi
  have e : i = 0 := by simpa using Nat.eq_zero_of_le_zero (by simpa using hi)
  subst i
  simpa [scaled] using hf.1

private theorem grows {p : ℕ} {f : ℕ → ZMod p} {s : List ℤ} {v : ℤ} {j : ℕ}
    (old : Follows f s) (len : s.length = j + 1) (hit : f (j + 1) = scaled p v) :
    Follows f (s ++ [v]) := by
  intro i hi
  by_cases h : i < s.length
  · rw [List.getElem_append_left h]
    exact old i h
  · have eq : i = s.length := by simp at hi; omega
    subst i
    simp only [List.getElem_append_right (le_refl s.length), Nat.sub_self, List.getElem_cons_zero]
    simpa [len] using hit

private theorem visited_iff {p : ℕ} {f : ℕ → ZMod p} {s : List ℤ} {j : ℕ}
    (hist : Follows f s) (len : s.length = j + 1) (v : ZMod p) :
    (∃ i ≤ j, f i = v) ↔ v ∈ s.map (scaled p) := by
  constructor
  · rintro ⟨i, hi, hv⟩
    have ib : i < s.length := by omega
    rw [hist i ib] at hv
    exact List.mem_map.mpr ⟨s[i], List.getElem_mem ib, hv⟩
  · intro hv
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨i, by omega, (hist i hi).trans eq⟩

private theorem next_moves {p : ℕ} {f : ℕ → ZMod p} {s : List ℤ} {j : ℕ}
    {v r l : ℤ} (tail : Tail p f) (hist : Follows f s)
    (len : s.length = j + 1) (last : s[j]? = some v) (limit : j + 1 ≤ p / 2)
    (hr : v + (2 * (j : ℤ) + 1) = r) (hl : v - (2 * (j : ℤ) + 1) = l) :
    ((¬ IsSquare (scaled p r) ∧ scaled p r ∉ s.map (scaled p)) → f (j + 1) = scaled p r) ∧
    ((IsSquare (scaled p r) ∨ scaled p r ∈ s.map (scaled p)) → f (j + 1) = scaled p l) ∧
    (¬ IsSquare (f (j + 1)) ∧ f (j + 1) ∉ s.map (scaled p)) := by
  obtain ⟨_, distinct, nonsquare, rule⟩ := tail
  have jb : j < s.length := by omega
  rw [List.getElem?_eq_getElem jb, Option.some.injEq] at last
  have cur : f j = scaled p v := by rw [hist j jb, last]
  have er : f j + 4 * (2 * (j : ZMod p) + 1) = scaled p r := by
    rw [cur, ← hr]
    simp only [scaled, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    push_cast
    ring
  have el : f j - 4 * (2 * (j : ZMod p) + 1) = scaled p l := by
    rw [cur, ← hl]
    simp only [scaled, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    push_cast
    ring
  obtain ⟨choices, forced⟩ := rule j limit
  rw [er, el] at choices
  rw [er] at forced
  have newNoSquare := nonsquare (j + 1) (by omega) limit
  have newFresh : f (j + 1) ∉ s.map (scaled p) := by
    intro seen
    obtain ⟨i, hi, eq⟩ := (visited_iff hist len _).mpr seen
    exact (distinct i (j + 1) (by omega) limit) eq
  refine ⟨?_, ?_, newNoSquare, newFresh⟩
  · rintro ⟨ns, new⟩
    exact forced ⟨ns, fun i hi eq => new ((visited_iff hist len _).mp ⟨i, hi, eq⟩)⟩
  · intro unavailable
    rcases choices with rflEq | lEq
    · rw [rflEq] at newNoSquare newFresh
      rcases unavailable with sq | old
      · exact (newNoSquare sq).elim
      · exact (newFresh old).elim
    · exact lEq

private theorem nonzero_of_small {p : ℕ} (hp : 20000 < p) {v : ℤ}
    (hne : v ≠ 0) (hsmall : v.natAbs ≤ 1000) : (v : ZMod p) ≠ 0 := by
  intro e
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp e
  have h := Int.natAbs_le_of_dvd_ne_zero hd hne
  simp at h
  omega

private theorem not_mem_of_small {p : ℕ} [Fact p.Prime] (hp : 20000 < p)
    {v : ℤ} {s : List ℤ} (hv : -1000 ≤ v ∧ v ≤ 1000)
    (hs : ∀ a ∈ s, -1000 ≤ a ∧ a ≤ 1000) (fresh : v ∉ s) :
    scaled p v ∉ s.map (scaled p) := by
  intro h
  obtain ⟨a, ha, e⟩ := List.mem_map.mp h
  have four : (4 : ZMod p) ≠ 0 := by
    exact_mod_cast nonzero_of_small hp (by decide : (4 : ℤ) ≠ 0) (by decide)
  have castEq : (a : ZMod p) = (v : ZMod p) := mul_left_cancel₀ four e
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a v p).mp castEq
  have hsmall : (v - a).natAbs < (p : ℤ).natAbs := by
    have := hs a ha
    simp
    omega
  have eq : v - a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall
  have ae : a = v := by omega
  exact fresh (ae ▸ ha)

private theorem scaled_square_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (v : ℤ) :
    (¬ IsSquare (scaled p v)) ↔ legendreSym p v = -1 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro e
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp e
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  rw [← quadraticChar_neg_one_iff_not_isSquare, scaled, map_mul,
    show (4 : ZMod p) = 2 ^ 2 by norm_num, quadraticChar_sq_one' htwo, one_mul]
  rfl

private theorem char_cases {p : ℕ} [Fact p.Prime] (hp : 20000 < p) {v : ℤ}
    (hne : v ≠ 0) (hsmall : v.natAbs ≤ 1000) :
    legendreSym p v = 1 ∨ legendreSym p v = -1 :=
  legendreSym.eq_one_or_neg_one p (nonzero_of_small hp hne hsmall)

private theorem char_square {p : ℕ} [Fact p.Prime] (hp : 20000 < p) {v : ℤ}
    (hne : v ≠ 0) (hsmall : v.natAbs ≤ 1000) : legendreSym p (v ^ 2) = 1 :=
  legendreSym.sq_one' p (nonzero_of_small hp hne hsmall)

private theorem square_of_symbol {p : ℕ} [Fact p.Prime] (hp : 2 < p) {v : ℤ}
    (h : legendreSym p v = 1) : IsSquare (scaled p v) := by
  by_contra no
  have e := (scaled_square_iff hp v).mp no
  omega

private theorem sign_minus_one {p : ℕ} [Fact p.Prime] (hmod : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  apply (legendreSym.eq_neg_one_iff p).mpr
  exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp (by simpa using h) hmod

private theorem sign_two_negative {p : ℕ} [Fact p.Prime] (_hp : 2 < p) (hmod : p % 8 = 3) :
    legendreSym p 2 = -1 := by
  apply (legendreSym.eq_neg_one_iff p).mpr
  intro h
  have e := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp (by simpa using h)
  omega

private theorem sign_two_positive {p : ℕ} [Fact p.Prime] (hp : 2 < p) (hmod : p % 8 = 7) :
    legendreSym p 2 = 1 := by
  have htwo : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro e
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp e
    have := Int.natAbs_le_of_dvd_ne_zero hd (by decide : (2 : ℤ) ≠ 0)
    simp at this
    omega
  apply (legendreSym.eq_one_iff p htwo).mpr
  simpa using (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr hmod)

private theorem nonsquare_iff_euler {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) :
    (¬ IsSquare x) ↔ x ^ (p / 2) = -1 := by
  by_cases hx : x = 0
  · simp [hx, zero_pow (by omega : p / 2 ≠ 0)]
  rw [ZMod.euler_criterion p hx]
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp e
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have one : (1 : ZMod p) ≠ -1 := by
    intro e
    apply two
    rw [← one_add_one_eq_two]
    exact add_eq_zero_iff_eq_neg.mpr e
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h | h
  · simp [h, one]
  · simp [h, Ne.symm one]

private def scaledResidue (p : ℕ) (v : ℤ) : ℕ := ((4 * v) % (p : ℤ)).toNat

private theorem scaledResidue_eq_val {p : ℕ} (hp : 0 < p) (v : ℤ) :
    scaledResidue p v = (scaled p v).val := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have emod : (scaledResidue p v : ℤ) = (4 * v) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
  have above : (scaledResidue p v : ℤ) < (p : ℤ) := by
    rw [emod]
    exact Int.emod_lt_of_pos (4 * v) hpz
  have lt : scaledResidue p v < p := by
    exact_mod_cast above
  have cast_eq : (scaledResidue p v : ZMod p) = scaled p v := by
    rw [← Int.cast_natCast, emod, ZMod.intCast_mod]
    simp [scaled]
  rw [← cast_eq, ZMod.val_natCast, Nat.mod_eq_of_lt lt]

private def modPower (a e m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun bit _ r => (if bit then a * (r * r) else r * r) % m) e

private theorem modPower_eq (a e m : ℕ) : modPower a e m = a ^ e % m := by
  induction e using Nat.binaryRec with
  | zero => simp [modPower]
  | bit bit e ih =>
    unfold modPower
    rw [Nat.binaryRec_eq _ _ (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change ((if bit then a * (modPower a e m * modPower a e m)
      else modPower a e m * modPower a e m) % m) = a ^ (e.bit bit) % m
    rw [ih]
    cases bit
    · change (a^e % m * (a^e % m)) % m = a^(e.bit false) % m
      rw [← Nat.mul_mod, show e.bit false = e + e by simp [Nat.bit,two_mul], pow_add]
    · change (a*(a^e % m * (a^e % m))) % m = a^(e.bit true) % m
      calc
        _ = (a % m * ((a^e % m * (a^e % m)) % m)) % m := Nat.mul_mod a _ m
        _ = (a * (a^e * a^e)) % m := by rw [← Nat.mul_mod (a^e), ← Nat.mul_mod]
        _ = _ := by rw [show e.bit true = (e + e) + 1 by simp [Nat.bit,two_mul],
          pow_succ, pow_add, Nat.mul_comm a]

private def available (p : ℕ) (s : List ℤ) (v : ℤ) : Bool :=
  decide (modPower (scaledResidue p v) (p / 2) p = p - 1) &&
    !(s.map (scaledResidue p)).contains (scaledResidue p v)

private theorem available_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (s : List ℤ) (v : ℤ) :
    available p s v = true ↔ (¬ IsSquare (scaled p v) ∧ scaled p v ∉ s.map (scaled p)) := by
  let x := scaled p v
  have powval : (x ^ (p / 2)).val = x.val ^ (p / 2) % p := calc
    (x ^ (p / 2)).val = (((x.val ^ (p / 2) : ℕ) : ZMod p)).val := by
      rw [Nat.cast_pow]
      exact congrArg (fun z : ZMod p => (z ^ (p / 2)).val) (ZMod.natCast_zmod_val x).symm
    _ = _ := ZMod.val_natCast p _
  have negval : (-1 : ZMod p).val = p - 1 := by
    cases p with
    | zero => omega
    | succ p => exact ZMod.val_neg_one p
  have eq : x ^ (p / 2) = -1 ↔ x.val ^ (p / 2) % p = p - 1 := by
    rw [← powval, ← negval]
    exact (ZMod.val_injective p).eq_iff.symm
  have hpr : 0 < p := by omega
  simp [available, modPower_eq, nonsquare_iff_euler hp, eq, x, scaledResidue_eq_val hpr,
    List.mem_map, (ZMod.val_injective p).eq_iff]

private def smallWalk (p : ℕ) : ℕ → Option (List ℤ)
  | 0 => some [0]
  | j + 1 => do
    let s ← smallWalk p j
    let v := s[j]?.getD 0
    let r := v + (2 * (j : ℤ) + 1)
    let l := v - (2 * (j : ℤ) + 1)
    if available p s r then some (s ++ [r])
    else if available p s l then some (s ++ [l])
    else none

private theorem walk_represents {p : ℕ} [Fact p.Prime] (hp : 2 < p) {f : ℕ → ZMod p}
    (tail : Tail p f) (m : ℕ) (hm : m ≤ p / 2) :
    ∃ s, smallWalk p m = some s ∧ s.length = m + 1 ∧ Follows f s := by
  induction m with
  | zero => exact ⟨[0], rfl, rfl, starts tail⟩
  | succ j ih =>
    obtain ⟨s, prev, len, hhist⟩ := ih (by omega)
    let v := s[j]?.getD 0
    let r := v + (2 * (j : ℤ) + 1)
    let l := v - (2 * (j : ℤ) + 1)
    have last : s[j]? = some v := by
      have jb : j < s.length := by omega
      simp [v, List.getElem?_eq_getElem jb]
    have edges := next_moves (r := r) (l := l) tail hhist len last hm rfl rfl
    have unroll : smallWalk p (j + 1) =
        if available p s r then some (s ++ [r])
        else if available p s l then some (s ++ [l]) else none := by
      rw [smallWalk, prev]
      rfl
    by_cases rr : available p s r = true
    · exact ⟨s ++ [r], by simpa [rr] using unroll, by simp [len],
        grows hhist len (edges.1 ((available_iff hp s r).mp rr))⟩
    · have noRight : IsSquare (scaled p r) ∨ scaled p r ∈ s.map (scaled p) := by
        rw [available_iff hp s r] at rr
        by_contra! contra
        exact rr contra
      have en := edges.2.1 noRight
      have leftAvailable : available p s l = true := by
        apply (available_iff hp s l).mpr
        simpa only [en] using edges.2.2
      exact ⟨s ++ [l], by simpa [rr, leftAvailable] using unroll, by simp [len], grows hhist len en⟩




private def checkCandidate (i divisor : ℕ) : Bool :=
  let p := 8*i+7
  if divisor = 0 then (smallWalk p 27).isNone
  else decide (1 < divisor ∧ divisor < p ∧ p%divisor = 0)

private theorem checked_candidate {i divisor : ℕ} (ok : checkCandidate i divisor = true)
    (prime : (8*i+7).Prime) : smallWalk (8*i+7) 27 = none := by
  by_cases zero : divisor = 0
  · simpa only [checkCandidate,zero,if_true,Option.isNone_iff_eq_none] using ok
  · have comp : 1 < divisor ∧ divisor < 8*i+7 ∧ (8*i+7)%divisor = 0 := by
      simpa only [checkCandidate,zero,if_false,decide_eq_true_eq] using ok
    have dvd : divisor ∣ 8*i+7 := Nat.dvd_of_mod_eq_zero comp.2.2
    obtain one | whole := (Nat.dvd_prime prime).mp dvd <;> omega

private def checkBand : ℕ → List ℕ → Bool
  | _, [] => true
  | start, d::rest => checkCandidate start d && checkBand (start+1) rest

private theorem checked_row {start : ℕ} {rows : List ℕ} (ok : checkBand start rows = true)
    {i : ℕ} (fits : i < rows.length) (prime : (8*(start+i)+7).Prime) :
    smallWalk (8*(start+i)+7) 27 = none := by
  induction rows generalizing start i with
  | nil => simp at fits
  | cons div rows ih =>
    have checks : checkCandidate start div = true ∧ checkBand (start+1) rows = true := by
      simpa only [checkBand,Bool.and_eq_true] using ok
    cases i with
    | zero =>
      simpa only [Nat.add_zero] using
        checked_candidate checks.1 (by simpa only [Nat.add_zero] using prime)
    | succ i =>
      have index : start + (i + 1) = (start + 1) + i := by omega
      rw [index] at prime ⊢
      exact ih checks.2 (Nat.lt_of_succ_lt_succ fits) prime


private def divisors0 : List ℕ := [0,7,3,17,5,3,19,13,3,5,11,3,0,0,3,7,0,3,0,5,3,11,7,3,5,19,3,0,0,3,0,0,3,13,5,3,7,17,3,5,0,3,0,7,3,0,13,3,0,5,3,0,0,3,5,23,3,7,0,3,0,0,3,19]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band0 : checkBand 62 divisors0 = true := by decide +kernel
private theorem length0 : divisors0.length = 64 := by decide +kernel


private def divisors1 : List ℕ := [5,3,0,0,3,5,0,3,13,0,3,0,11,3,7,5,3,0,19,3,5,7,3,11,17,3,0,0,3,29,5,3,31,0,3,5,0,3,0,0,3,17,7,3,0,5,3,13,0,3,5,0,3,0,0,3,7,0,3,0,5,3,0,7]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band1 : checkBand 126 divisors1 = true := by decide +kernel
private theorem length1 : divisors1.length = 64 := by decide +kernel


private def divisors2 : List ℕ := [3,5,0,3,0,0,3,0,37,3,0,5,3,7,11,3,5,0,3,23,7,3,13,29,3,11,5,3,17,0,3,5,0,3,7,13,3,0,0,3,0,5,3,0,0,3,5,11,3,19,41,3,29,0,3,7,5,3,11,0,3,5,7,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band2 : checkBand 190 divisors2 = true := by decide +kernel
private theorem length2 : divisors2.length = 64 := by decide +kernel


private def divisors3 : List ℕ := [0,23,3,0,19,3,0,5,3,0,13,3,5,0,3,17,11,3,37,7,3,0,5,3,23,0,3,5,31,3,43,0,3,7,0,3,13,5,3,0,7,3,5,0,3,0,29,3,0,11,3,0,5,3,7,37,3,5,0,3,11,7,3,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band3 : checkBand 254 divisors3 = true := by decide +kernel
private theorem length3 : divisors3.length = 64 := by decide +kernel


private def divisors4 : List ℕ := [0,3,17,5,3,0,23,3,5,43,3,7,0,3,0,0,3,0,5,3,0,0,3,5,13,3,31,0,3,11,0,3,7,5,3,19,17,3,5,7,3,0,0,3,0,41,3,0,5,3,13,11,3,5,19,3,0,31,3,0,7,3,11,5]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band4 : checkBand 318 divisors4 = true := by decide +kernel
private theorem length4 : divisors4.length = 64 := by decide +kernel


private def divisors5 : List ℕ := [3,37,0,3,5,29,3,0,53,3,7,23,3,0,5,3,0,7,3,5,11,3,41,17,3,13,0,3,19,5,3,7,0,3,5,0,3,0,7,3,17,0,3,0,5,3,47,19,3,5,0,3,7,11,3,31,0,3,0,5,3,53,0,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band5 : checkBand 382 divisors5 = true := by decide +kernel
private theorem length5 : divisors5.length = 64 := by decide +kernel


private def divisors6 : List ℕ := [5,0,3,59,0,3,0,0,3,7,5,3,0,13,3,5,7,3,0,0,3,19,11,3,0,5,3,17,29,3,5,0,3,11,0,3,0,7,3,13,5,3,0,0,3,5,0,3,37,0,3,7,13,3,0,5,3,29,7,3,5,17,3,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band6 : checkBand 446 divisors6 = true := by decide +kernel
private theorem length6 : divisors6.length = 64 := by decide +kernel


private def divisors7 : List ℕ := [61,3,11,0,3,0,5,3,7,0,3,5,47,3,13,7,3,41,0,3,31,5,3,0,11,3,5,13,3,7,0,3,43,19,3,11,5,3,0,53,3,5,0,3,23,0,3,0,17,3,7,5,3,13,0,3,5,7,3,47,0,3,0,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band7 : checkBand 510 divisors7 = true := by decide +kernel
private theorem length7 : divisors7.length = 64 := by decide +kernel


private def divisors8 : List ℕ := [3,17,5,3,11,0,3,5,0,3,0,43,3,0,7,3,29,5,3,0,0,3,5,0,3,0,11,3,7,0,3,37,5,3,0,7,3,5,0,3,0,13,3,0,0,3,0,5,3,7,0,3,5,0,3,0,7,3,61,11,3,0,5,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band8 : checkBand 574 divisors8 = true := by decide +kernel
private theorem length8 : divisors8.length = 64 := by decide +kernel


private def divisors9 : List ℕ := [19,0,3,5,37,3,7,0,3,71,29,3,41,5,3,0,13,3,5,19,3,0,17,3,0,47,3,7,5,3,0,23,3,5,7,3,0,0,3,11,0,3,13,5,3,0,0,3,5,0,3,0,0,3,23,7,3,19,5,3,0,11,3,5]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band9 : checkBand 638 divisors9 = true := by decide +kernel
private theorem length9 : divisors9.length = 64 := by decide +kernel


private def divisors10 : List ℕ := [0,3,0,0,3,7,53,3,11,5,3,0,7,3,5,0,3,13,73,3,0,0,3,0,5,3,7,0,3,5,11,3,0,7,3,0,23,3,0,5,3,11,59,3,5,31,3,7,0,3,19,37,3,0,5,3,13,0,3,5,17,3,29,11]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band10 : checkBand 702 divisors10 = true := by decide +kernel
private theorem length10 : divisors10.length = 64 := by decide +kernel


private def divisors11 : List ℕ := [3,0,0,3,7,5,3,41,0,3,5,7,3,17,0,3,0,0,3,0,5,3,0,71,3,5,0,3,0,0,3,13,7,3,43,5,3,59,47,3,5,23,3,11,13,3,7,17,3,61,5,3,0,7,3,5,29,3,0,0,3,37,19,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band11 : checkBand 766 divisors11 = true := by decide +kernel
private theorem length11 : divisors11.length = 64 := by decide +kernel


private def divisors12 : List ℕ := [17,5,3,7,0,3,5,0,3,0,7,3,11,43,3,67,5,3,0,13,3,5,0,3,7,41,3,0,0,3,71,5,3,0,11,3,5,53,3,0,0,3,0,0,3,7,5,3,79,0,3,5,7,3,0,19,3,0,13,3,0,5,3,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band12 : checkBand 830 divisors12 = true := by decide +kernel
private theorem length12 : divisors12.length = 64 := by decide +kernel


private def divisors13 : List ℕ := [0,3,5,11,3,23,0,3,31,7,3,0,5,3,11,29,3,5,67,3,13,17,3,7,0,3,53,5,3,19,7,3,5,13,3,43,11,3,17,31,3,0,5,3,7,73,3,5,19,3,0,7,3,0,0,3,0,5,3,13,0,3,5,79]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band13 : checkBand 894 divisors13 = true := by decide +kernel
private theorem length13 : divisors13.length = 64 := by decide +kernel


private def divisors14 : List ℕ := [3,7,0,3,0,11,3,0,5,3,23,0,3,5,43,3,11,37,3,0,41,3,7,5,3,17,0,3,5,7,3,0,0,3,13,0,3,31,5,3,61,19,3,5,71,3,0,13,3,11,7,3,0,5,3,0,23,3,5,17,3,41,0,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band14 : checkBand 958 divisors14 = true := by decide +kernel
private theorem length14 : divisors14.length = 64 := by decide +kernel


private def divisors15 : List ℕ := [7,0,3,29,5,3,0,7,3,5,0,3,17,0,3,19,0,3,11,5,3,7,13,3,5,83,3,37,7,3,0,0,3,0,5,3,43,61,3,5,11,3,7,0,3,0,17,3,13,5,3,11,0,3,5,0,3,53,0,3,0,13,3,7]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band15 : checkBand 1022 divisors15 = true := by decide +kernel
private theorem length15 : divisors15.length = 64 := by decide +kernel


private def divisors16 : List ℕ := [5,3,31,0,3,5,7,3,19,11,3,0,59,3,0,5,3,0,0,3,5,0,3,13,0,3,29,7,3,79,5,3,0,17,3,5,13,3,0,0,3,7,11,3,83,5,3,47,7,3,5,0,3,11,0,3,41,0,3,89,5,3,7,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band16 : checkBand 1086 divisors16 = true := by decide +kernel
private theorem length16 : divisors16.length = 64 := by decide +kernel


private def divisors17 : List ℕ := [3,5,23,3,0,7,3,59,73,3,37,5,3,0,0,3,5,0,3,7,17,3,11,0,3,23,5,3,0,0,3,5,0,3,0,53,3,13,0,3,7,5,3,0,11,3,5,7,3,29,13,3,0,0,3,11,5,3,19,0,3,5,31,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band17 : checkBand 1150 divisors17 = true := by decide +kernel
private theorem length17 : divisors17.length = 64 := by decide +kernel


private def divisors18 : List ℕ := [0,71,3,0,7,3,0,5,3,0,41,3,5,11,3,0,43,3,7,0,3,0,5,3,11,7,3,5,61,3,23,0,3,67,97,3,0,5,3,7,0,3,5,29,3,0,7,3,0,0,3,13,5,3,0,0,3,5,17,3,7,59,3,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band18 : checkBand 1214 divisors18 = true := by decide +kernel
private theorem length18 : divisors18.length = 64 := by decide +kernel


private def divisors19 : List ℕ := [13,3,0,5,3,0,19,3,5,0,3,17,23,3,0,11,3,7,5,3,0,0,3,5,7,3,11,31,3,0,37,3,0,5,3,23,67,3,5,13,3,0,0,3,19,7,3,0,5,3,0,0,3,5,0,3,59,0,3,7,0,3,17,5]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band19 : checkBand 1278 divisors19 = true := by decide +kernel
private theorem length19 : divisors19.length = 64 := by decide +kernel


private def divisors20 : List ℕ := [3,13,7,3,5,41,3,0,101,3,79,0,3,0,5,3,7,11,3,5,0,3,61,7,3,31,47,3,11,5,3,29,17,3,5,73,3,7,0,3,13,0,3,0,5,3,41,0,3,5,11,3,0,13,3,53,19,3,7,5,3,11,0,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band20 : checkBand 1342 divisors20 = true := by decide +kernel
private theorem length20 : divisors20.length = 64 := by decide +kernel


private def divisors21 : List ℕ := [5,7,3,0,0,3,89,0,3,47,5,3,0,37,3,5,0,3,0,11,3,0,7,3,0,5,3,0,13,3,5,0,3,0,0,3,7,0,3,43,5,3,67,7,3,5,59,3,103,19,3,107,11,3,13,5,3,7,0,3,5,0,3,11]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band21 : checkBand 1406 divisors21 = true := by decide +kernel
private theorem length21 : divisors21.length = 64 := by decide +kernel


private def divisors22 : List ℕ := [7,3,0,13,3,0,5,3,0,0,3,5,0,3,7,0,3,0,43,3,0,5,3,17,0,3,5,23,3,13,0,3,11,53,3,7,5,3,0,47,3,5,7,3,0,67,3,0,29,3,23,5,3,73,11,3,5,17,3,0,37,3,0,7]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band22 : checkBand 1470 divisors22 = true := by decide +kernel
private theorem length22 : divisors22.length = 64 := by decide +kernel


private def divisors23 : List ℕ := [3,11,5,3,13,97,3,5,0,3,17,83,3,7,0,3,19,5,3,31,7,3,5,11,3,0,0,3,0,0,3,0,5,3,7,19,3,5,0,3,43,7,3,13,17,3,0,5,3,0,31,3,5,0,3,7,11,3,0,41,3,17,5,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band23 : checkBand 1534 divisors23 = true := by decide +kernel
private theorem length23 : divisors23.length = 64 := by decide +kernel


private def divisors24 : List ℕ := [0,0,3,5,0,3,37,29,3,19,61,3,7,5,3,0,0,3,5,7,3,0,0,3,0,11,3,0,5,3,83,13,3,5,0,3,11,23,3,0,7,3,0,5,3,0,0,3,5,0,3,67,47,3,7,101,3,13,5,3,23,7,3,5]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band24 : checkBand 1598 divisors24 = true := by decide +kernel
private theorem length24 : divisors24.length = 64 := by decide +kernel


private def divisors25 : List ℕ := [53,3,19,0,3,11,13,3,0,5,3,7,0,3,5,31,3,89,7,3,0,19,3,0,5,3,59,11,3,5,29,3,7,0,3,17,0,3,11,5,3,43,23,3,5,13,3,0,0,3,71,0,3,7,5,3,0,0,3,5,7,3,0,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band25 : checkBand 1662 divisors25 = true := by decide +kernel
private theorem length25 : divisors25.length = 64 := by decide +kernel


private def divisors26 : List ℕ := [3,23,0,3,61,5,3,11,0,3,5,0,3,31,19,3,73,7,3,0,5,3,17,0,3,5,37,3,101,11,3,7,0,3,0,5,3,103,7,3,5,0,3,0,31,3,13,23,3,0,5,3,7,29,3,5,17,3,109,7,3,0,11,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band26 : checkBand 1726 divisors26 = true := by decide +kernel
private theorem length26 : divisors26.length = 64 := by decide +kernel


private def divisors27 : List ℕ := [0,5,3,113,83,3,5,19,3,7,0,3,0,0,3,0,5,3,29,0,3,5,0,3,0,73,3,0,0,3,7,5,3,0,13,3,5,7,3,0,97,3,11,17,3,19,5,3,47,41,3,5,23,3,0,0,3,0,7,3,13,5,3,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band27 : checkBand 1790 divisors27 = true := by decide +kernel
private theorem length27 : divisors27.length = 64 := by decide +kernel


private def divisors28 : List ℕ := [11,3,5,89,3,0,0,3,7,13,3,11,5,3,0,7,3,5,0,3,53,43,3,83,0,3,41,5,3,7,17,3,5,11,3,13,7,3,19,109,3,29,5,3,11,0,3,5,13,3,7,79,3,0,0,3,0,5,3,61,0,3,5,67]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band28 : checkBand 1854 divisors28 = true := by decide +kernel
private theorem length28 : divisors28.length = 64 := by decide +kernel


private def divisors29 : List ℕ := [3,0,11,3,0,0,3,7,5,3,13,0,3,5,7,3,23,17,3,37,0,3,0,5,3,0,0,3,5,0,3,19,0,3,17,7,3,0,5,3,0,0,3,5,41,3,11,0,3,7,19,3,0,5,3,0,7,3,5,0,3,47,13,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band29 : checkBand 1918 divisors29 = true := by decide +kernel
private theorem length29 : divisors29.length = 64 := by decide +kernel


private def divisors30 : List ℕ := [29,59,3,0,5,3,7,0,3,5,107,3,0,7,3,11,0,3,0,5,3,17,43,3,5,0,3,7,0,3,0,0,3,0,5,3,31,11,3,5,0,3,97,19,3,0,0,3,7,5,3,53,73,3,5,7,3,0,29,3,59,83,3,13]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band30 : checkBand 1982 divisors30 = true := by decide +kernel
private theorem length30 : divisors30.length = 64 := by decide +kernel


private def divisors31 : List ℕ := [5,3,37,23,3,5,11,3,17,0,3,101,7,3,0,5,3,11,0,3,5,71,3,29,0,3,7,47,3,0,5,3,0,7,3,5,19,3,13,11,3,0,17,3,43,5,3,7,0,3,5,13,3,107,7,3,0,0,3,17,5,3,0,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band31 : checkBand 2046 divisors31 = true := by decide +kernel
private theorem length31 : divisors31.length = 64 := by decide +kernel


private def divisors32 : List ℕ := [3,5,0,3,7,0,3,0,11,3,19,5,3,13,89,3,5,29,3,11,0,3,113,43,3,7,5,3,71,17,3,5,7,3,0,0,3,0,0,3,0,5,3,0,0,3,5,61,3,37,59,3,11,7,3,0,5,3,0,0,3,5,0,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band32 : checkBand 2110 divisors32 = true := by decide +kernel
private theorem length32 : divisors32.length = 64 := by decide +kernel


private def divisors33 : List ℕ := [127,13,3,7,0,3,73,5,3,0,7,3,5,23,3,0,17,3,53,0,3,11,5,3,7,0,3,5,0,3,31,7,3,17,41,3,23,5,3,89,13,3,5,11,3,7,109,3,0,0,3,0,5,3,11,0,3,5,0,3,19,31,3,0]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band33 : checkBand 2174 divisors33 = true := by decide +kernel
private theorem length33 : divisors33.length = 64 := by decide +kernel


private def divisors34 : List ℕ := [0,3,7,5,3,29,0,3,5,7,3,41,11,3,67,13,3,0,5,3,17,101,3,5,43,3,0,0,3,0,7,3,37,5,3,0,0,3,5,0,3,13,71,3,7,11,3,0,5,3,0,7,3,5,13,3,11,0,3,31,53,3,79,5]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band34 : checkBand 2238 divisors34 = true := by decide +kernel
private theorem length34 : divisors34.length = 64 := by decide +kernel


private def divisors35 : List ℕ := [3,7,0,3,5,37,3,17,7,3,0,107,3,97,5,3,13,67,3,5,0,3,7,23,3,11,31,3,29,5,3,0,0,3,5,59,3,0,61,3,0,17,3,7,5,3,19,11,3,5,7,3,0,47,3,13,113,3,11,5,3,0,0,3]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band35 : checkBand 2302 divisors35 = true := by decide +kernel
private theorem length35 : divisors35.length = 64 := by decide +kernel


private def divisors36 : List ℕ := [5,19,3,0,13,3,41,7,3,83,5,3,0,79,3,5,11,3,0,0,3,7,29,3,31,5,3,11,7,3,5,0,3,73,0,3,47,0,3,19,5,3,7,13,3,5,97,3,0,7,3,23,37,3,107,5,3,0,19,3,5,0,3,7]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band36 : checkBand 2366 divisors36 = true := by decide +kernel
private theorem length36 : divisors36.length = 64 := by decide +kernel


private def divisors37 : List ℕ := [0,3,0,0,3,13,5,3,109,131,3,5,0,3,0,17,3,0,11,3,7,5,3,67,41,3,5,7,3,11,0,3,17,23,3,0,5,3,0,0,3,5,73,3,13,29,3,43,7,3,89,5,3,31,103,3,5,13,3,0,0,3,7,71]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band37 : checkBand 2430 divisors37 = true := by decide +kernel
private theorem length37 : divisors37.length = 64 := by decide +kernel


private def divisors38 : List ℕ := [3,41,5,3,0,7]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 25000000 in
private theorem band38 : checkBand 2494 divisors38 = true := by decide +kernel
private theorem length38 : divisors38.length = 6 := by decide +kernel


private theorem finite_index {i : ℕ} (low : 62 ≤ i) (high : i < 2500)
    (prime : (8*i+7).Prime) : smallWalk (8*i+7) 27 = none := by
  by_cases h0 : i < 126
  · have h : i-62 < divisors0.length := by rw [length0]; omega
    have hp : (8*(62+(i-62))+7).Prime := by simpa [show 62+(i-62)=i by omega] using prime
    have hrun := checked_row band0 h hp
    rwa [show 62+(i-62)=i by omega] at hrun
  by_cases h1 : i < 190
  · have h : i-126 < divisors1.length := by rw [length1]; omega
    have hp : (8*(126+(i-126))+7).Prime := by simpa [show 126+(i-126)=i by omega] using prime
    have hrun := checked_row band1 h hp
    rwa [show 126+(i-126)=i by omega] at hrun
  by_cases h2 : i < 254
  · have h : i-190 < divisors2.length := by rw [length2]; omega
    have hp : (8*(190+(i-190))+7).Prime := by simpa [show 190+(i-190)=i by omega] using prime
    have hrun := checked_row band2 h hp
    rwa [show 190+(i-190)=i by omega] at hrun
  by_cases h3 : i < 318
  · have h : i-254 < divisors3.length := by rw [length3]; omega
    have hp : (8*(254+(i-254))+7).Prime := by simpa [show 254+(i-254)=i by omega] using prime
    have hrun := checked_row band3 h hp
    rwa [show 254+(i-254)=i by omega] at hrun
  by_cases h4 : i < 382
  · have h : i-318 < divisors4.length := by rw [length4]; omega
    have hp : (8*(318+(i-318))+7).Prime := by simpa [show 318+(i-318)=i by omega] using prime
    have hrun := checked_row band4 h hp
    rwa [show 318+(i-318)=i by omega] at hrun
  by_cases h5 : i < 446
  · have h : i-382 < divisors5.length := by rw [length5]; omega
    have hp : (8*(382+(i-382))+7).Prime := by simpa [show 382+(i-382)=i by omega] using prime
    have hrun := checked_row band5 h hp
    rwa [show 382+(i-382)=i by omega] at hrun
  by_cases h6 : i < 510
  · have h : i-446 < divisors6.length := by rw [length6]; omega
    have hp : (8*(446+(i-446))+7).Prime := by simpa [show 446+(i-446)=i by omega] using prime
    have hrun := checked_row band6 h hp
    rwa [show 446+(i-446)=i by omega] at hrun
  by_cases h7 : i < 574
  · have h : i-510 < divisors7.length := by rw [length7]; omega
    have hp : (8*(510+(i-510))+7).Prime := by simpa [show 510+(i-510)=i by omega] using prime
    have hrun := checked_row band7 h hp
    rwa [show 510+(i-510)=i by omega] at hrun
  by_cases h8 : i < 638
  · have h : i-574 < divisors8.length := by rw [length8]; omega
    have hp : (8*(574+(i-574))+7).Prime := by simpa [show 574+(i-574)=i by omega] using prime
    have hrun := checked_row band8 h hp
    rwa [show 574+(i-574)=i by omega] at hrun
  by_cases h9 : i < 702
  · have h : i-638 < divisors9.length := by rw [length9]; omega
    have hp : (8*(638+(i-638))+7).Prime := by simpa [show 638+(i-638)=i by omega] using prime
    have hrun := checked_row band9 h hp
    rwa [show 638+(i-638)=i by omega] at hrun
  by_cases h10 : i < 766
  · have h : i-702 < divisors10.length := by rw [length10]; omega
    have hp : (8*(702+(i-702))+7).Prime := by simpa [show 702+(i-702)=i by omega] using prime
    have hrun := checked_row band10 h hp
    rwa [show 702+(i-702)=i by omega] at hrun
  by_cases h11 : i < 830
  · have h : i-766 < divisors11.length := by rw [length11]; omega
    have hp : (8*(766+(i-766))+7).Prime := by simpa [show 766+(i-766)=i by omega] using prime
    have hrun := checked_row band11 h hp
    rwa [show 766+(i-766)=i by omega] at hrun
  by_cases h12 : i < 894
  · have h : i-830 < divisors12.length := by rw [length12]; omega
    have hp : (8*(830+(i-830))+7).Prime := by simpa [show 830+(i-830)=i by omega] using prime
    have hrun := checked_row band12 h hp
    rwa [show 830+(i-830)=i by omega] at hrun
  by_cases h13 : i < 958
  · have h : i-894 < divisors13.length := by rw [length13]; omega
    have hp : (8*(894+(i-894))+7).Prime := by simpa [show 894+(i-894)=i by omega] using prime
    have hrun := checked_row band13 h hp
    rwa [show 894+(i-894)=i by omega] at hrun
  by_cases h14 : i < 1022
  · have h : i-958 < divisors14.length := by rw [length14]; omega
    have hp : (8*(958+(i-958))+7).Prime := by simpa [show 958+(i-958)=i by omega] using prime
    have hrun := checked_row band14 h hp
    rwa [show 958+(i-958)=i by omega] at hrun
  by_cases h15 : i < 1086
  · have h : i-1022 < divisors15.length := by rw [length15]; omega
    have hp : (8*(1022+(i-1022))+7).Prime := by simpa [show 1022+(i-1022)=i by omega] using prime
    have hrun := checked_row band15 h hp
    rwa [show 1022+(i-1022)=i by omega] at hrun
  by_cases h16 : i < 1150
  · have h : i-1086 < divisors16.length := by rw [length16]; omega
    have hp : (8*(1086+(i-1086))+7).Prime := by simpa [show 1086+(i-1086)=i by omega] using prime
    have hrun := checked_row band16 h hp
    rwa [show 1086+(i-1086)=i by omega] at hrun
  by_cases h17 : i < 1214
  · have h : i-1150 < divisors17.length := by rw [length17]; omega
    have hp : (8*(1150+(i-1150))+7).Prime := by simpa [show 1150+(i-1150)=i by omega] using prime
    have hrun := checked_row band17 h hp
    rwa [show 1150+(i-1150)=i by omega] at hrun
  by_cases h18 : i < 1278
  · have h : i-1214 < divisors18.length := by rw [length18]; omega
    have hp : (8*(1214+(i-1214))+7).Prime := by simpa [show 1214+(i-1214)=i by omega] using prime
    have hrun := checked_row band18 h hp
    rwa [show 1214+(i-1214)=i by omega] at hrun
  by_cases h19 : i < 1342
  · have h : i-1278 < divisors19.length := by rw [length19]; omega
    have hp : (8*(1278+(i-1278))+7).Prime := by simpa [show 1278+(i-1278)=i by omega] using prime
    have hrun := checked_row band19 h hp
    rwa [show 1278+(i-1278)=i by omega] at hrun
  by_cases h20 : i < 1406
  · have h : i-1342 < divisors20.length := by rw [length20]; omega
    have hp : (8*(1342+(i-1342))+7).Prime := by simpa [show 1342+(i-1342)=i by omega] using prime
    have hrun := checked_row band20 h hp
    rwa [show 1342+(i-1342)=i by omega] at hrun
  by_cases h21 : i < 1470
  · have h : i-1406 < divisors21.length := by rw [length21]; omega
    have hp : (8*(1406+(i-1406))+7).Prime := by simpa [show 1406+(i-1406)=i by omega] using prime
    have hrun := checked_row band21 h hp
    rwa [show 1406+(i-1406)=i by omega] at hrun
  by_cases h22 : i < 1534
  · have h : i-1470 < divisors22.length := by rw [length22]; omega
    have hp : (8*(1470+(i-1470))+7).Prime := by simpa [show 1470+(i-1470)=i by omega] using prime
    have hrun := checked_row band22 h hp
    rwa [show 1470+(i-1470)=i by omega] at hrun
  by_cases h23 : i < 1598
  · have h : i-1534 < divisors23.length := by rw [length23]; omega
    have hp : (8*(1534+(i-1534))+7).Prime := by simpa [show 1534+(i-1534)=i by omega] using prime
    have hrun := checked_row band23 h hp
    rwa [show 1534+(i-1534)=i by omega] at hrun
  by_cases h24 : i < 1662
  · have h : i-1598 < divisors24.length := by rw [length24]; omega
    have hp : (8*(1598+(i-1598))+7).Prime := by simpa [show 1598+(i-1598)=i by omega] using prime
    have hrun := checked_row band24 h hp
    rwa [show 1598+(i-1598)=i by omega] at hrun
  by_cases h25 : i < 1726
  · have h : i-1662 < divisors25.length := by rw [length25]; omega
    have hp : (8*(1662+(i-1662))+7).Prime := by simpa [show 1662+(i-1662)=i by omega] using prime
    have hrun := checked_row band25 h hp
    rwa [show 1662+(i-1662)=i by omega] at hrun
  by_cases h26 : i < 1790
  · have h : i-1726 < divisors26.length := by rw [length26]; omega
    have hp : (8*(1726+(i-1726))+7).Prime := by simpa [show 1726+(i-1726)=i by omega] using prime
    have hrun := checked_row band26 h hp
    rwa [show 1726+(i-1726)=i by omega] at hrun
  by_cases h27 : i < 1854
  · have h : i-1790 < divisors27.length := by rw [length27]; omega
    have hp : (8*(1790+(i-1790))+7).Prime := by simpa [show 1790+(i-1790)=i by omega] using prime
    have hrun := checked_row band27 h hp
    rwa [show 1790+(i-1790)=i by omega] at hrun
  by_cases h28 : i < 1918
  · have h : i-1854 < divisors28.length := by rw [length28]; omega
    have hp : (8*(1854+(i-1854))+7).Prime := by simpa [show 1854+(i-1854)=i by omega] using prime
    have hrun := checked_row band28 h hp
    rwa [show 1854+(i-1854)=i by omega] at hrun
  by_cases h29 : i < 1982
  · have h : i-1918 < divisors29.length := by rw [length29]; omega
    have hp : (8*(1918+(i-1918))+7).Prime := by simpa [show 1918+(i-1918)=i by omega] using prime
    have hrun := checked_row band29 h hp
    rwa [show 1918+(i-1918)=i by omega] at hrun
  by_cases h30 : i < 2046
  · have h : i-1982 < divisors30.length := by rw [length30]; omega
    have hp : (8*(1982+(i-1982))+7).Prime := by simpa [show 1982+(i-1982)=i by omega] using prime
    have hrun := checked_row band30 h hp
    rwa [show 1982+(i-1982)=i by omega] at hrun
  by_cases h31 : i < 2110
  · have h : i-2046 < divisors31.length := by rw [length31]; omega
    have hp : (8*(2046+(i-2046))+7).Prime := by simpa [show 2046+(i-2046)=i by omega] using prime
    have hrun := checked_row band31 h hp
    rwa [show 2046+(i-2046)=i by omega] at hrun
  by_cases h32 : i < 2174
  · have h : i-2110 < divisors32.length := by rw [length32]; omega
    have hp : (8*(2110+(i-2110))+7).Prime := by simpa [show 2110+(i-2110)=i by omega] using prime
    have hrun := checked_row band32 h hp
    rwa [show 2110+(i-2110)=i by omega] at hrun
  by_cases h33 : i < 2238
  · have h : i-2174 < divisors33.length := by rw [length33]; omega
    have hp : (8*(2174+(i-2174))+7).Prime := by simpa [show 2174+(i-2174)=i by omega] using prime
    have hrun := checked_row band33 h hp
    rwa [show 2174+(i-2174)=i by omega] at hrun
  by_cases h34 : i < 2302
  · have h : i-2238 < divisors34.length := by rw [length34]; omega
    have hp : (8*(2238+(i-2238))+7).Prime := by simpa [show 2238+(i-2238)=i by omega] using prime
    have hrun := checked_row band34 h hp
    rwa [show 2238+(i-2238)=i by omega] at hrun
  by_cases h35 : i < 2366
  · have h : i-2302 < divisors35.length := by rw [length35]; omega
    have hp : (8*(2302+(i-2302))+7).Prime := by simpa [show 2302+(i-2302)=i by omega] using prime
    have hrun := checked_row band35 h hp
    rwa [show 2302+(i-2302)=i by omega] at hrun
  by_cases h36 : i < 2430
  · have h : i-2366 < divisors36.length := by rw [length36]; omega
    have hp : (8*(2366+(i-2366))+7).Prime := by simpa [show 2366+(i-2366)=i by omega] using prime
    have hrun := checked_row band36 h hp
    rwa [show 2366+(i-2366)=i by omega] at hrun
  by_cases h37 : i < 2494
  · have h : i-2430 < divisors37.length := by rw [length37]; omega
    have hp : (8*(2430+(i-2430))+7).Prime := by simpa [show 2430+(i-2430)=i by omega] using prime
    have hrun := checked_row band37 h hp
    rwa [show 2430+(i-2430)=i by omega] at hrun
  have h : i-2494 < divisors38.length := by rw [length38]; omega
  have hp : (8*(2494+(i-2494))+7).Prime := by simpa [show 2494+(i-2494)=i by omega] using prime
  have hrun := checked_row band38 h hp
  rwa [show 2494+(i-2494)=i by omega] at hrun

private theorem finite_exhaustion {p : ℕ} (large : 500 < p)
    (small : p < 20000) (residue : p%8 = 7) (prime : p.Prime) :
    smallWalk p 27 = none := by
  have shape : 8*(p/8)+7 = p := by omega
  have hp : (8*(p/8)+7).Prime := by rw [shape]; exact prime
  have result := finite_index (show 62 ≤ p/8 by omega) (show p/8 < 2500 by omega) hp
  rwa [shape] at result

private theorem exhausted {p : ℕ} [Fact p.Prime] (large : 500 < p) (small : p ≤ 20000)
    (residue : p % 8 = 7) {f : ℕ → ZMod p} (tail : Tail p f) : False := by
  have lt : p < 20000 := by omega
  have checked := finite_exhaustion large lt residue (Fact.out : p.Prime)
  obtain ⟨s, result, _, _⟩ := walk_represents (by omega : 2 < p) tail 27 (by omega)
  rw [result] at checked
  contradiction


set_option maxHeartbeats 8000000 in
private theorem second_prefix {p : ℕ} [Fact p.Prime] (hp : 20000 < p)
    (hmod : p % 8 = 7) {f : ℕ → ZMod p} (tail : Tail p f) (position : f 23 = 444) :
    f 27 = (820 : ZMod p) ∨ f 27 = (1244 : ZMod p) := by
  have hp2 : 2 < p := by omega
  have cminus := sign_minus_one (p := p) (by omega : p % 4 = 3)
  have c2 := sign_two_positive hp2 hmod
  have path0 := starts tail
  have edges0 := next_moves (j := 0) (v := (0 : ℤ))
    (r := (1 : ℤ)) (l := (-1 : ℤ)) tail path0
    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
  have cr0 : legendreSym p (1 : ℤ) = 1 := by
    calc
      _ = legendreSym p ((1 : ℤ)) := rfl
      _ = _ := by simp only [legendreSym.at_one] <;> norm_num
  have jump0 : f 1 = scaled p (-1 : ℤ) := edges0.2.1 (Or.inl (square_of_symbol hp2 cr0))
  have path1 := grows path0 (by decide +kernel) jump0
  have edges1 := next_moves (j := 1) (v := (-1 : ℤ))
    (r := (2 : ℤ)) (l := (-4 : ℤ)) tail path1
    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
  have cr1 : legendreSym p (2 : ℤ) = 1 := by
    calc
      _ = legendreSym p ((2 : ℤ)) := rfl
      _ = _ := by simp only [c2] <;> norm_num
  have jump1 : f 2 = scaled p (-4 : ℤ) := edges1.2.1 (Or.inl (square_of_symbol hp2 cr1))
  have path2 := grows path1 (by decide +kernel) jump1
  have edges2 := next_moves (j := 2) (v := (-4 : ℤ))
    (r := (1 : ℤ)) (l := (-9 : ℤ)) tail path2
    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
  have cr2 : legendreSym p (1 : ℤ) = 1 := by
    calc
      _ = legendreSym p ((1 : ℤ)) := rfl
      _ = _ := by simp only [legendreSym.at_one] <;> norm_num
  have jump2 : f 3 = scaled p (-9 : ℤ) := edges2.2.1 (Or.inl (square_of_symbol hp2 cr2))
  have path3 := grows path2 (by decide +kernel) jump2
  have edges3 := next_moves (j := 3) (v := (-9 : ℤ))
    (r := (-2 : ℤ)) (l := (-16 : ℤ)) tail path3
    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
  have cr3 : legendreSym p (-2 : ℤ) = -1 := by
    calc
      _ = legendreSym p ((-1 : ℤ) * (2 : ℤ)) := rfl
      _ = _ := by simp only [legendreSym.mul, cminus, c2] <;> norm_num
  have fresh3 : scaled p (-2 : ℤ) ∉
    ([0, -1, -4, -9] : List ℤ).map (scaled p) :=
      not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have jump3 : f 4 = scaled p (-2 : ℤ) := edges3.1 ⟨(scaled_square_iff hp2 _).mpr cr3, fresh3⟩
  have path4 := grows path3 (by decide +kernel) jump3
  have edges4 := next_moves (j := 4) (v := (-2 : ℤ))
    (r := (7 : ℤ)) (l := (-11 : ℤ)) tail path4
    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
  rcases char_cases hp (v := (7 : ℤ)) (by decide +kernel) (by decide +kernel) with c7 | c7
  ·
    have cr4 : legendreSym p (7 : ℤ) = 1 := by
      calc
        _ = legendreSym p ((7 : ℤ)) := rfl
        _ = _ := by simp only [c7] <;> norm_num
    have jump4 : f 5 = scaled p (-11 : ℤ) := edges4.2.1 (Or.inl (square_of_symbol hp2 cr4))
    rcases char_cases hp (v := (11 : ℤ)) (by decide +kernel) (by decide +kernel) with c11 | c11
    ·
      have path5 := grows path4 (by decide +kernel) jump4
      have edges5 := next_moves (j := 5) (v := (-11 : ℤ))
        (r := (0 : ℤ)) (l := (-22 : ℤ)) tail path5
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
      have jump5 : f 6 = scaled p (-22 : ℤ) := edges5.2.1 (Or.inr (List.mem_map.mpr ⟨(0 : ℤ), by decide +kernel, rfl⟩))
      have path6 := grows path5 (by decide +kernel) jump5
      have edges6 := next_moves (j := 6) (v := (-22 : ℤ))
        (r := (-9 : ℤ)) (l := (-35 : ℤ)) tail path6
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
      have jump6 : f 7 = scaled p (-35 : ℤ) := edges6.2.1 (Or.inr (List.mem_map.mpr ⟨(-9 : ℤ), by decide +kernel, rfl⟩))
      rcases char_cases hp (v := (5 : ℤ)) (by decide +kernel) (by decide +kernel) with c5 | c5
      ·
        have path7 := grows path6 (by decide +kernel) jump6
        have edges7 := next_moves (j := 7) (v := (-35 : ℤ))
          (r := (-20 : ℤ)) (l := (-50 : ℤ)) tail path7
          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
        have cr7 : legendreSym p (-20 : ℤ) = -1 := by
          have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
          calc
            _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) ^ 2 * (5 : ℤ)) := rfl
            _ = _ := by simp only [legendreSym.mul, cminus, csquare, c5] <;> norm_num
        have fresh7 : scaled p (-20 : ℤ) ∉
          ([0, -1, -4, -9, -2, -11, -22, -35] : List ℤ).map (scaled p) :=
            not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
        have jump7 : f 8 = scaled p (-20 : ℤ) := edges7.1 ⟨(scaled_square_iff hp2 _).mpr cr7, fresh7⟩
        have path8 := grows path7 (by decide +kernel) jump7
        have edges8 := next_moves (j := 8) (v := (-20 : ℤ))
          (r := (-3 : ℤ)) (l := (-37 : ℤ)) tail path8
          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
        rcases char_cases hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel) with c3 | c3
        ·
          have cr8 : legendreSym p (-3 : ℤ) = -1 := by
            calc
              _ = legendreSym p ((-1 : ℤ) * (3 : ℤ)) := rfl
              _ = _ := by simp only [legendreSym.mul, cminus, c3] <;> norm_num
          have fresh8 : scaled p (-3 : ℤ) ∉
            ([0, -1, -4, -9, -2, -11, -22, -35, -20] : List ℤ).map (scaled p) :=
              not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
          have jump8 : f 9 = scaled p (-3 : ℤ) := edges8.1 ⟨(scaled_square_iff hp2 _).mpr cr8, fresh8⟩
          have path9 := grows path8 (by decide +kernel) jump8
          have edges9 := next_moves (j := 9) (v := (-3 : ℤ))
            (r := (16 : ℤ)) (l := (-22 : ℤ)) tail path9
            (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
          have cr9 : legendreSym p (16 : ℤ) = 1 := by
            have csquare := char_square hp (v := (4 : ℤ)) (by decide +kernel) (by decide +kernel)
            calc
              _ = legendreSym p ((4 : ℤ) ^ 2) := rfl
              _ = _ := by simp only [csquare] <;> norm_num
          have jump9 : f 10 = scaled p (-22 : ℤ) := edges9.2.1 (Or.inl (square_of_symbol hp2 cr9))
          exfalso
          apply edges9.2.2.2
          rw [jump9]
          exact List.mem_map.mpr ⟨(-22 : ℤ), by decide +kernel, rfl⟩
        ·
          have cr8 : legendreSym p (-3 : ℤ) = 1 := by
            calc
              _ = legendreSym p ((-1 : ℤ) * (3 : ℤ)) := rfl
              _ = _ := by simp only [legendreSym.mul, cminus, c3] <;> norm_num
          have jump8 : f 9 = scaled p (-37 : ℤ) := edges8.2.1 (Or.inl (square_of_symbol hp2 cr8))
          rcases char_cases hp (v := (37 : ℤ)) (by decide +kernel) (by decide +kernel) with c37 | c37
          ·
            have path9 := grows path8 (by decide +kernel) jump8
            have edges9 := next_moves (j := 9) (v := (-37 : ℤ))
              (r := (-18 : ℤ)) (l := (-56 : ℤ)) tail path9
              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
            have cr9 : legendreSym p (-18 : ℤ) = -1 := by
              have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
              calc
                _ = legendreSym p ((-1 : ℤ) * (3 : ℤ) ^ 2 * (2 : ℤ)) := rfl
                _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2] <;> norm_num
            have fresh9 : scaled p (-18 : ℤ) ∉
              ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37] : List ℤ).map (scaled p) :=
                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
            have jump9 : f 10 = scaled p (-18 : ℤ) := edges9.1 ⟨(scaled_square_iff hp2 _).mpr cr9, fresh9⟩
            have path10 := grows path9 (by decide +kernel) jump9
            have edges10 := next_moves (j := 10) (v := (-18 : ℤ))
              (r := (3 : ℤ)) (l := (-39 : ℤ)) tail path10
              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
            have cr10 : legendreSym p (3 : ℤ) = -1 := by
              calc
                _ = legendreSym p ((3 : ℤ)) := rfl
                _ = _ := by simp only [c3] <;> norm_num
            have fresh10 : scaled p (3 : ℤ) ∉
              ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18] : List ℤ).map (scaled p) :=
                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
            have jump10 : f 11 = scaled p (3 : ℤ) := edges10.1 ⟨(scaled_square_iff hp2 _).mpr cr10, fresh10⟩
            have path11 := grows path10 (by decide +kernel) jump10
            have edges11 := next_moves (j := 11) (v := (3 : ℤ))
              (r := (26 : ℤ)) (l := (-20 : ℤ)) tail path11
              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
            rcases char_cases hp (v := (13 : ℤ)) (by decide +kernel) (by decide +kernel) with c13 | c13
            ·
              have cr11 : legendreSym p (26 : ℤ) = 1 := by
                calc
                  _ = legendreSym p ((2 : ℤ) * (13 : ℤ)) := rfl
                  _ = _ := by simp only [legendreSym.mul, c2, c13] <;> norm_num
              have jump11 : f 12 = scaled p (-20 : ℤ) := edges11.2.1 (Or.inl (square_of_symbol hp2 cr11))
              exfalso
              apply edges11.2.2.2
              rw [jump11]
              exact List.mem_map.mpr ⟨(-20 : ℤ), by decide +kernel, rfl⟩
            ·
              have cr11 : legendreSym p (26 : ℤ) = -1 := by
                calc
                  _ = legendreSym p ((2 : ℤ) * (13 : ℤ)) := rfl
                  _ = _ := by simp only [legendreSym.mul, c2, c13] <;> norm_num
              have fresh11 : scaled p (26 : ℤ) ∉
                ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3] : List ℤ).map (scaled p) :=
                  not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
              have jump11 : f 12 = scaled p (26 : ℤ) := edges11.1 ⟨(scaled_square_iff hp2 _).mpr cr11, fresh11⟩
              have path12 := grows path11 (by decide +kernel) jump11
              have edges12 := next_moves (j := 12) (v := (26 : ℤ))
                (r := (51 : ℤ)) (l := (1 : ℤ)) tail path12
                (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
              rcases char_cases hp (v := (17 : ℤ)) (by decide +kernel) (by decide +kernel) with c17 | c17
              ·
                have cr12 : legendreSym p (51 : ℤ) = -1 := by
                  calc
                    _ = legendreSym p ((3 : ℤ) * (17 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, c3, c17] <;> norm_num
                have fresh12 : scaled p (51 : ℤ) ∉
                  ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26] : List ℤ).map (scaled p) :=
                    not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                have jump12 : f 13 = scaled p (51 : ℤ) := edges12.1 ⟨(scaled_square_iff hp2 _).mpr cr12, fresh12⟩
                have path13 := grows path12 (by decide +kernel) jump12
                have edges13 := next_moves (j := 13) (v := (51 : ℤ))
                  (r := (78 : ℤ)) (l := (24 : ℤ)) tail path13
                  (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                have cr13 : legendreSym p (78 : ℤ) = 1 := by
                  calc
                    _ = legendreSym p ((2 : ℤ) * (3 : ℤ) * (13 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, c2, c3, c13] <;> norm_num
                have jump13 : f 14 = scaled p (24 : ℤ) := edges13.2.1 (Or.inl (square_of_symbol hp2 cr13))
                have path14 := grows path13 (by decide +kernel) jump13
                have edges14 := next_moves (j := 14) (v := (24 : ℤ))
                  (r := (53 : ℤ)) (l := (-5 : ℤ)) tail path14
                  (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                rcases char_cases hp (v := (53 : ℤ)) (by decide +kernel) (by decide +kernel) with c53 | c53
                ·
                  have cr14 : legendreSym p (53 : ℤ) = 1 := by
                    calc
                      _ = legendreSym p ((53 : ℤ)) := rfl
                      _ = _ := by simp only [c53] <;> norm_num
                  have jump14 : f 15 = scaled p (-5 : ℤ) := edges14.2.1 (Or.inl (square_of_symbol hp2 cr14))
                  have path15 := grows path14 (by decide +kernel) jump14
                  have edges15 := next_moves (j := 15) (v := (-5 : ℤ))
                    (r := (26 : ℤ)) (l := (-36 : ℤ)) tail path15
                    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                  have jump15 : f 16 = scaled p (-36 : ℤ) := edges15.2.1 (Or.inr (List.mem_map.mpr ⟨(26 : ℤ), by decide +kernel, rfl⟩))
                  have path16 := grows path15 (by decide +kernel) jump15
                  have edges16 := next_moves (j := 16) (v := (-36 : ℤ))
                    (r := (-3 : ℤ)) (l := (-69 : ℤ)) tail path16
                    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                  have cr16 : legendreSym p (-3 : ℤ) = 1 := by
                    calc
                      _ = legendreSym p ((-1 : ℤ) * (3 : ℤ)) := rfl
                      _ = _ := by simp only [legendreSym.mul, cminus, c3] <;> norm_num
                  have jump16 : f 17 = scaled p (-69 : ℤ) := edges16.2.1 (Or.inl (square_of_symbol hp2 cr16))
                  rcases char_cases hp (v := (23 : ℤ)) (by decide +kernel) (by decide +kernel) with c23 | c23
                  ·
                    have cl16 : legendreSym p (-69 : ℤ) = 1 := by
                      calc
                        _ = legendreSym p ((-1 : ℤ) * (3 : ℤ) * (23 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, cminus, c3, c23] <;> norm_num
                    exfalso
                    apply edges16.2.2.1
                    rw [jump16]
                    exact square_of_symbol hp2 cl16
                  ·
                    have path17 := grows path16 (by decide +kernel) jump16
                    have edges17 := next_moves (j := 17) (v := (-69 : ℤ))
                      (r := (-34 : ℤ)) (l := (-104 : ℤ)) tail path17
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have cr17 : legendreSym p (-34 : ℤ) = -1 := by
                      calc
                        _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) * (17 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, cminus, c2, c17] <;> norm_num
                    have fresh17 : scaled p (-34 : ℤ) ∉
                      ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, -5, -36, -69] : List ℤ).map (scaled p) :=
                        not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    have jump17 : f 18 = scaled p (-34 : ℤ) := edges17.1 ⟨(scaled_square_iff hp2 _).mpr cr17, fresh17⟩
                    have path18 := grows path17 (by decide +kernel) jump17
                    have edges18 := next_moves (j := 18) (v := (-34 : ℤ))
                      (r := (3 : ℤ)) (l := (-71 : ℤ)) tail path18
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have jump18 : f 19 = scaled p (-71 : ℤ) := edges18.2.1 (Or.inr (List.mem_map.mpr ⟨(3 : ℤ), by decide +kernel, rfl⟩))
                    rcases char_cases hp (v := (71 : ℤ)) (by decide +kernel) (by decide +kernel) with c71 | c71
                    ·
                      have path19 := grows path18 (by decide +kernel) jump18
                      have edges19 := next_moves (j := 19) (v := (-71 : ℤ))
                        (r := (-32 : ℤ)) (l := (-110 : ℤ)) tail path19
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr19 : legendreSym p (-32 : ℤ) = -1 := by
                        have csquare := char_square hp (v := (4 : ℤ)) (by decide +kernel) (by decide +kernel)
                        calc
                          _ = legendreSym p ((-1 : ℤ) * (4 : ℤ) ^ 2 * (2 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2] <;> norm_num
                      have fresh19 : scaled p (-32 : ℤ) ∉
                        ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, -5, -36, -69, -34, -71] : List ℤ).map (scaled p) :=
                          not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      have jump19 : f 20 = scaled p (-32 : ℤ) := edges19.1 ⟨(scaled_square_iff hp2 _).mpr cr19, fresh19⟩
                      have path20 := grows path19 (by decide +kernel) jump19
                      have edges20 := next_moves (j := 20) (v := (-32 : ℤ))
                        (r := (9 : ℤ)) (l := (-73 : ℤ)) tail path20
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr20 : legendreSym p (9 : ℤ) = 1 := by
                        have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                        calc
                          _ = legendreSym p ((3 : ℤ) ^ 2) := rfl
                          _ = _ := by simp only [csquare] <;> norm_num
                      have jump20 : f 21 = scaled p (-73 : ℤ) := edges20.2.1 (Or.inl (square_of_symbol hp2 cr20))
                      rcases char_cases hp (v := (73 : ℤ)) (by decide +kernel) (by decide +kernel) with c73 | c73
                      ·
                        have path21 := grows path20 (by decide +kernel) jump20
                        have edges21 := next_moves (j := 21) (v := (-73 : ℤ))
                          (r := (-30 : ℤ)) (l := (-116 : ℤ)) tail path21
                          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                        have cr21 : legendreSym p (-30 : ℤ) = 1 := by
                          calc
                            _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) * (3 : ℤ) * (5 : ℤ)) := rfl
                            _ = _ := by simp only [legendreSym.mul, cminus, c2, c3, c5] <;> norm_num
                        have jump21 : f 22 = scaled p (-116 : ℤ) := edges21.2.1 (Or.inl (square_of_symbol hp2 cr21))
                        rcases char_cases hp (v := (29 : ℤ)) (by decide +kernel) (by decide +kernel) with c29 | c29
                        ·
                          have path22 := grows path21 (by decide +kernel) jump21
                          have edges22 := next_moves (j := 22) (v := (-116 : ℤ))
                            (r := (-71 : ℤ)) (l := (-161 : ℤ)) tail path22
                            (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                          have jump22 : f 23 = scaled p (-161 : ℤ) := edges22.2.1 (Or.inr (List.mem_map.mpr ⟨(-71 : ℤ), by decide +kernel, rfl⟩))
                          have cl22 : legendreSym p (-161 : ℤ) = 1 := by
                            calc
                              _ = legendreSym p ((-1 : ℤ) * (7 : ℤ) * (23 : ℤ)) := rfl
                              _ = _ := by simp only [legendreSym.mul, cminus, c7, c23] <;> norm_num
                          exfalso
                          apply edges22.2.2.1
                          rw [jump22]
                          exact square_of_symbol hp2 cl22
                        ·
                          have cl21 : legendreSym p (-116 : ℤ) = 1 := by
                            have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                            calc
                              _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) ^ 2 * (29 : ℤ)) := rfl
                              _ = _ := by simp only [legendreSym.mul, cminus, csquare, c29] <;> norm_num
                          exfalso
                          apply edges21.2.2.1
                          rw [jump21]
                          exact square_of_symbol hp2 cl21
                      ·
                        have cl20 : legendreSym p (-73 : ℤ) = 1 := by
                          calc
                            _ = legendreSym p ((-1 : ℤ) * (73 : ℤ)) := rfl
                            _ = _ := by simp only [legendreSym.mul, cminus, c73] <;> norm_num
                        exfalso
                        apply edges20.2.2.1
                        rw [jump20]
                        exact square_of_symbol hp2 cl20
                    ·
                      have cl18 : legendreSym p (-71 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((-1 : ℤ) * (71 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, cminus, c71] <;> norm_num
                      exfalso
                      apply edges18.2.2.1
                      rw [jump18]
                      exact square_of_symbol hp2 cl18
                ·
                  have cr14 : legendreSym p (53 : ℤ) = -1 := by
                    calc
                      _ = legendreSym p ((53 : ℤ)) := rfl
                      _ = _ := by simp only [c53] <;> norm_num
                  have fresh14 : scaled p (53 : ℤ) ∉
                    ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24] : List ℤ).map (scaled p) :=
                      not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  have jump14 : f 15 = scaled p (53 : ℤ) := edges14.1 ⟨(scaled_square_iff hp2 _).mpr cr14, fresh14⟩
                  have path15 := grows path14 (by decide +kernel) jump14
                  have edges15 := next_moves (j := 15) (v := (53 : ℤ))
                    (r := (84 : ℤ)) (l := (22 : ℤ)) tail path15
                    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                  have cr15 : legendreSym p (84 : ℤ) = -1 := by
                    have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                    calc
                      _ = legendreSym p ((2 : ℤ) ^ 2 * (3 : ℤ) * (7 : ℤ)) := rfl
                      _ = _ := by simp only [legendreSym.mul, csquare, c3, c7] <;> norm_num
                  have fresh15 : scaled p (84 : ℤ) ∉
                    ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53] : List ℤ).map (scaled p) :=
                      not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  have jump15 : f 16 = scaled p (84 : ℤ) := edges15.1 ⟨(scaled_square_iff hp2 _).mpr cr15, fresh15⟩
                  have path16 := grows path15 (by decide +kernel) jump15
                  have edges16 := next_moves (j := 16) (v := (84 : ℤ))
                    (r := (117 : ℤ)) (l := (51 : ℤ)) tail path16
                    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                  have cr16 : legendreSym p (117 : ℤ) = -1 := by
                    have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                    calc
                      _ = legendreSym p ((3 : ℤ) ^ 2 * (13 : ℤ)) := rfl
                      _ = _ := by simp only [legendreSym.mul, csquare, c13] <;> norm_num
                  have fresh16 : scaled p (117 : ℤ) ∉
                    ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84] : List ℤ).map (scaled p) :=
                      not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  have jump16 : f 17 = scaled p (117 : ℤ) := edges16.1 ⟨(scaled_square_iff hp2 _).mpr cr16, fresh16⟩
                  have path17 := grows path16 (by decide +kernel) jump16
                  have edges17 := next_moves (j := 17) (v := (117 : ℤ))
                    (r := (152 : ℤ)) (l := (82 : ℤ)) tail path17
                    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                  rcases char_cases hp (v := (19 : ℤ)) (by decide +kernel) (by decide +kernel) with c19 | c19
                  ·
                    have cr17 : legendreSym p (152 : ℤ) = 1 := by
                      have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((2 : ℤ) ^ 2 * (2 : ℤ) * (19 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c2, c19] <;> norm_num
                    have jump17 : f 18 = scaled p (82 : ℤ) := edges17.2.1 (Or.inl (square_of_symbol hp2 cr17))
                    rcases char_cases hp (v := (41 : ℤ)) (by decide +kernel) (by decide +kernel) with c41 | c41
                    ·
                      have cl17 : legendreSym p (82 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((2 : ℤ) * (41 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, c2, c41] <;> norm_num
                      exfalso
                      apply edges17.2.2.1
                      rw [jump17]
                      exact square_of_symbol hp2 cl17
                    ·
                      have path18 := grows path17 (by decide +kernel) jump17
                      have edges18 := next_moves (j := 18) (v := (82 : ℤ))
                        (r := (119 : ℤ)) (l := (45 : ℤ)) tail path18
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr18 : legendreSym p (119 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((7 : ℤ) * (17 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, c7, c17] <;> norm_num
                      have jump18 : f 19 = scaled p (45 : ℤ) := edges18.2.1 (Or.inl (square_of_symbol hp2 cr18))
                      have cl18 : legendreSym p (45 : ℤ) = 1 := by
                        have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                        calc
                          _ = legendreSym p ((3 : ℤ) ^ 2 * (5 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, csquare, c5] <;> norm_num
                      exfalso
                      apply edges18.2.2.1
                      rw [jump18]
                      exact square_of_symbol hp2 cl18
                  ·
                    have cr17 : legendreSym p (152 : ℤ) = -1 := by
                      have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((2 : ℤ) ^ 2 * (2 : ℤ) * (19 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c2, c19] <;> norm_num
                    have fresh17 : scaled p (152 : ℤ) ∉
                      ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117] : List ℤ).map (scaled p) :=
                        not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    have jump17 : f 18 = scaled p (152 : ℤ) := edges17.1 ⟨(scaled_square_iff hp2 _).mpr cr17, fresh17⟩
                    have path18 := grows path17 (by decide +kernel) jump17
                    have edges18 := next_moves (j := 18) (v := (152 : ℤ))
                      (r := (189 : ℤ)) (l := (115 : ℤ)) tail path18
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have cr18 : legendreSym p (189 : ℤ) = -1 := by
                      have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((3 : ℤ) ^ 2 * (3 : ℤ) * (7 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c3, c7] <;> norm_num
                    have fresh18 : scaled p (189 : ℤ) ∉
                      ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152] : List ℤ).map (scaled p) :=
                        not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    have jump18 : f 19 = scaled p (189 : ℤ) := edges18.1 ⟨(scaled_square_iff hp2 _).mpr cr18, fresh18⟩
                    have path19 := grows path18 (by decide +kernel) jump18
                    have edges19 := next_moves (j := 19) (v := (189 : ℤ))
                      (r := (228 : ℤ)) (l := (150 : ℤ)) tail path19
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have cr19 : legendreSym p (228 : ℤ) = 1 := by
                      have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((2 : ℤ) ^ 2 * (3 : ℤ) * (19 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c3, c19] <;> norm_num
                    have jump19 : f 20 = scaled p (150 : ℤ) := edges19.2.1 (Or.inl (square_of_symbol hp2 cr19))
                    have path20 := grows path19 (by decide +kernel) jump19
                    have edges20 := next_moves (j := 20) (v := (150 : ℤ))
                      (r := (191 : ℤ)) (l := (109 : ℤ)) tail path20
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    rcases char_cases hp (v := (191 : ℤ)) (by decide +kernel) (by decide +kernel) with c191 | c191
                    ·
                      have cr20 : legendreSym p (191 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((191 : ℤ)) := rfl
                          _ = _ := by simp only [c191] <;> norm_num
                      have jump20 : f 21 = scaled p (109 : ℤ) := edges20.2.1 (Or.inl (square_of_symbol hp2 cr20))
                      rcases char_cases hp (v := (109 : ℤ)) (by decide +kernel) (by decide +kernel) with c109 | c109
                      ·
                        have cl20 : legendreSym p (109 : ℤ) = 1 := by
                          calc
                            _ = legendreSym p ((109 : ℤ)) := rfl
                            _ = _ := by simp only [c109] <;> norm_num
                        exfalso
                        apply edges20.2.2.1
                        rw [jump20]
                        exact square_of_symbol hp2 cl20
                      ·
                        have path21 := grows path20 (by decide +kernel) jump20
                        have edges21 := next_moves (j := 21) (v := (109 : ℤ))
                          (r := (152 : ℤ)) (l := (66 : ℤ)) tail path21
                          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                        have jump21 : f 22 = scaled p (66 : ℤ) := edges21.2.1 (Or.inr (List.mem_map.mpr ⟨(152 : ℤ), by decide +kernel, rfl⟩))
                        have path22 := grows path21 (by decide +kernel) jump21
                        have edges22 := next_moves (j := 22) (v := (66 : ℤ))
                          (r := (111 : ℤ)) (l := (21 : ℤ)) tail path22
                          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                        have cr22 : legendreSym p (111 : ℤ) = -1 := by
                          calc
                            _ = legendreSym p ((3 : ℤ) * (37 : ℤ)) := rfl
                            _ = _ := by simp only [legendreSym.mul, c3, c37] <;> norm_num
                        have fresh22 : scaled p (111 : ℤ) ∉
                          ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 109, 66] : List ℤ).map (scaled p) :=
                            not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                        have jump22 : f 23 = scaled p (111 : ℤ) := edges22.1 ⟨(scaled_square_iff hp2 _).mpr cr22, fresh22⟩
                        have path23 := grows path22 (by decide +kernel) jump22
                        have edges23 := next_moves (j := 23) (v := (111 : ℤ))
                          (r := (158 : ℤ)) (l := (64 : ℤ)) tail path23
                          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                        rcases char_cases hp (v := (79 : ℤ)) (by decide +kernel) (by decide +kernel) with c79 | c79
                        ·
                          have cr23 : legendreSym p (158 : ℤ) = 1 := by
                            calc
                              _ = legendreSym p ((2 : ℤ) * (79 : ℤ)) := rfl
                              _ = _ := by simp only [legendreSym.mul, c2, c79] <;> norm_num
                          have jump23 : f 24 = scaled p (64 : ℤ) := edges23.2.1 (Or.inl (square_of_symbol hp2 cr23))
                          have cl23 : legendreSym p (64 : ℤ) = 1 := by
                            have csquare := char_square hp (v := (8 : ℤ)) (by decide +kernel) (by decide +kernel)
                            calc
                              _ = legendreSym p ((8 : ℤ) ^ 2) := rfl
                              _ = _ := by simp only [csquare] <;> norm_num
                          exfalso
                          apply edges23.2.2.1
                          rw [jump23]
                          exact square_of_symbol hp2 cl23
                        ·
                          have cr23 : legendreSym p (158 : ℤ) = -1 := by
                            calc
                              _ = legendreSym p ((2 : ℤ) * (79 : ℤ)) := rfl
                              _ = _ := by simp only [legendreSym.mul, c2, c79] <;> norm_num
                          have fresh23 : scaled p (158 : ℤ) ∉
                            ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 109, 66, 111] : List ℤ).map (scaled p) :=
                              not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                          have jump23 : f 24 = scaled p (158 : ℤ) := edges23.1 ⟨(scaled_square_iff hp2 _).mpr cr23, fresh23⟩
                          have path24 := grows path23 (by decide +kernel) jump23
                          have edges24 := next_moves (j := 24) (v := (158 : ℤ))
                            (r := (207 : ℤ)) (l := (109 : ℤ)) tail path24
                            (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                          rcases char_cases hp (v := (23 : ℤ)) (by decide +kernel) (by decide +kernel) with c23 | c23
                          ·
                            have cr24 : legendreSym p (207 : ℤ) = 1 := by
                              have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((3 : ℤ) ^ 2 * (23 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, csquare, c23] <;> norm_num
                            have jump24 : f 25 = scaled p (109 : ℤ) := edges24.2.1 (Or.inl (square_of_symbol hp2 cr24))
                            exfalso
                            apply edges24.2.2.2
                            rw [jump24]
                            exact List.mem_map.mpr ⟨(109 : ℤ), by decide +kernel, rfl⟩
                          ·
                            have cr24 : legendreSym p (207 : ℤ) = -1 := by
                              have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((3 : ℤ) ^ 2 * (23 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, csquare, c23] <;> norm_num
                            have fresh24 : scaled p (207 : ℤ) ∉
                              ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 109, 66, 111, 158] : List ℤ).map (scaled p) :=
                                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                            have jump24 : f 25 = scaled p (207 : ℤ) := edges24.1 ⟨(scaled_square_iff hp2 _).mpr cr24, fresh24⟩
                            have path25 := grows path24 (by decide +kernel) jump24
                            have edges25 := next_moves (j := 25) (v := (207 : ℤ))
                              (r := (258 : ℤ)) (l := (156 : ℤ)) tail path25
                              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                            rcases char_cases hp (v := (43 : ℤ)) (by decide +kernel) (by decide +kernel) with c43 | c43
                            ·
                              have cr25 : legendreSym p (258 : ℤ) = -1 := by
                                calc
                                  _ = legendreSym p ((2 : ℤ) * (3 : ℤ) * (43 : ℤ)) := rfl
                                  _ = _ := by simp only [legendreSym.mul, c2, c3, c43] <;> norm_num
                              have fresh25 : scaled p (258 : ℤ) ∉
                                ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 109, 66, 111, 158, 207] : List ℤ).map (scaled p) :=
                                  not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                              have jump25 : f 26 = scaled p (258 : ℤ) := edges25.1 ⟨(scaled_square_iff hp2 _).mpr cr25, fresh25⟩
                              have path26 := grows path25 (by decide +kernel) jump25
                              have edges26 := next_moves (j := 26) (v := (258 : ℤ))
                                (r := (311 : ℤ)) (l := (205 : ℤ)) tail path26
                                (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                              rcases char_cases hp (v := (311 : ℤ)) (by decide +kernel) (by decide +kernel) with c311 | c311
                              ·
                                have cr26 : legendreSym p (311 : ℤ) = 1 := by
                                  calc
                                    _ = legendreSym p ((311 : ℤ)) := rfl
                                    _ = _ := by simp only [c311] <;> norm_num
                                have jump26 : f 27 = scaled p (205 : ℤ) := edges26.2.1 (Or.inl (square_of_symbol hp2 cr26))
                                rcases char_cases hp (v := (41 : ℤ)) (by decide +kernel) (by decide +kernel) with c41 | c41
                                ·
                                  have cl26 : legendreSym p (205 : ℤ) = 1 := by
                                    calc
                                      _ = legendreSym p ((5 : ℤ) * (41 : ℤ)) := rfl
                                      _ = _ := by simp only [legendreSym.mul, c5, c41] <;> norm_num
                                  exfalso
                                  apply edges26.2.2.1
                                  rw [jump26]
                                  exact square_of_symbol hp2 cl26
                                ·
                                  have path27 := grows path26 (by decide +kernel) jump26
                                  apply Or.inl
                                  calc
                                    f 27 = scaled p (205 : ℤ) := path27 27 (by decide +kernel)
                                    _ = 820 := by norm_num [scaled]
                              ·
                                have cr26 : legendreSym p (311 : ℤ) = -1 := by
                                  calc
                                    _ = legendreSym p ((311 : ℤ)) := rfl
                                    _ = _ := by simp only [c311] <;> norm_num
                                have fresh26 : scaled p (311 : ℤ) ∉
                                  ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 109, 66, 111, 158, 207, 258] : List ℤ).map (scaled p) :=
                                    not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                                have jump26 : f 27 = scaled p (311 : ℤ) := edges26.1 ⟨(scaled_square_iff hp2 _).mpr cr26, fresh26⟩
                                have path27 := grows path26 (by decide +kernel) jump26
                                apply Or.inr
                                calc
                                  f 27 = scaled p (311 : ℤ) := path27 27 (by decide +kernel)
                                  _ = 1244 := by norm_num [scaled]
                            ·
                              have cr25 : legendreSym p (258 : ℤ) = 1 := by
                                calc
                                  _ = legendreSym p ((2 : ℤ) * (3 : ℤ) * (43 : ℤ)) := rfl
                                  _ = _ := by simp only [legendreSym.mul, c2, c3, c43] <;> norm_num
                              have jump25 : f 26 = scaled p (156 : ℤ) := edges25.2.1 (Or.inl (square_of_symbol hp2 cr25))
                              have cl25 : legendreSym p (156 : ℤ) = 1 := by
                                have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                                calc
                                  _ = legendreSym p ((2 : ℤ) ^ 2 * (3 : ℤ) * (13 : ℤ)) := rfl
                                  _ = _ := by simp only [legendreSym.mul, csquare, c3, c13] <;> norm_num
                              exfalso
                              apply edges25.2.2.1
                              rw [jump25]
                              exact square_of_symbol hp2 cl25
                    ·
                      have cr20 : legendreSym p (191 : ℤ) = -1 := by
                        calc
                          _ = legendreSym p ((191 : ℤ)) := rfl
                          _ = _ := by simp only [c191] <;> norm_num
                      have fresh20 : scaled p (191 : ℤ) ∉
                        ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150] : List ℤ).map (scaled p) :=
                          not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      have jump20 : f 21 = scaled p (191 : ℤ) := edges20.1 ⟨(scaled_square_iff hp2 _).mpr cr20, fresh20⟩
                      have path21 := grows path20 (by decide +kernel) jump20
                      have edges21 := next_moves (j := 21) (v := (191 : ℤ))
                        (r := (234 : ℤ)) (l := (148 : ℤ)) tail path21
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr21 : legendreSym p (234 : ℤ) = -1 := by
                        have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                        calc
                          _ = legendreSym p ((3 : ℤ) ^ 2 * (2 : ℤ) * (13 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, csquare, c2, c13] <;> norm_num
                      have fresh21 : scaled p (234 : ℤ) ∉
                        ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 191] : List ℤ).map (scaled p) :=
                          not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      have jump21 : f 22 = scaled p (234 : ℤ) := edges21.1 ⟨(scaled_square_iff hp2 _).mpr cr21, fresh21⟩
                      have path22 := grows path21 (by decide +kernel) jump21
                      have edges22 := next_moves (j := 22) (v := (234 : ℤ))
                        (r := (279 : ℤ)) (l := (189 : ℤ)) tail path22
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      rcases char_cases hp (v := (31 : ℤ)) (by decide +kernel) (by decide +kernel) with c31 | c31
                      ·
                        have cr22 : legendreSym p (279 : ℤ) = 1 := by
                          have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                          calc
                            _ = legendreSym p ((3 : ℤ) ^ 2 * (31 : ℤ)) := rfl
                            _ = _ := by simp only [legendreSym.mul, csquare, c31] <;> norm_num
                        have jump22 : f 23 = scaled p (189 : ℤ) := edges22.2.1 (Or.inl (square_of_symbol hp2 cr22))
                        exfalso
                        apply edges22.2.2.2
                        rw [jump22]
                        exact List.mem_map.mpr ⟨(189 : ℤ), by decide +kernel, rfl⟩
                      ·
                        have cr22 : legendreSym p (279 : ℤ) = -1 := by
                          have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                          calc
                            _ = legendreSym p ((3 : ℤ) ^ 2 * (31 : ℤ)) := rfl
                            _ = _ := by simp only [legendreSym.mul, csquare, c31] <;> norm_num
                        have fresh22 : scaled p (279 : ℤ) ∉
                          ([0, -1, -4, -9, -2, -11, -22, -35, -20, -37, -18, 3, 26, 51, 24, 53, 84, 117, 152, 189, 150, 191, 234] : List ℤ).map (scaled p) :=
                            not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                        have jump22 : f 23 = scaled p (279 : ℤ) := edges22.1 ⟨(scaled_square_iff hp2 _).mpr cr22, fresh22⟩
                        have path23 := grows path22 (by decide +kernel) jump22
                        exfalso
                        have other : f 23 = (1116 : ZMod p) := by
                          convert path23 23 (by decide +kernel) using 1 <;> norm_num [scaled]
                        have bad : (1116 : ZMod p) - 444 = 0 := sub_eq_zero.mpr (other.symm.trans position)
                        apply nonzero_of_small hp (v := 672) (by decide) (by decide)
                        convert bad using 1 <;> ring
              ·
                have cr12 : legendreSym p (51 : ℤ) = 1 := by
                  calc
                    _ = legendreSym p ((3 : ℤ) * (17 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, c3, c17] <;> norm_num
                have jump12 : f 13 = scaled p (1 : ℤ) := edges12.2.1 (Or.inl (square_of_symbol hp2 cr12))
                have cl12 : legendreSym p (1 : ℤ) = 1 := by
                  calc
                    _ = legendreSym p ((1 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.at_one] <;> norm_num
                exfalso
                apply edges12.2.2.1
                rw [jump12]
                exact square_of_symbol hp2 cl12
          ·
            have cl8 : legendreSym p (-37 : ℤ) = 1 := by
              calc
                _ = legendreSym p ((-1 : ℤ) * (37 : ℤ)) := rfl
                _ = _ := by simp only [legendreSym.mul, cminus, c37] <;> norm_num
            exfalso
            apply edges8.2.2.1
            rw [jump8]
            exact square_of_symbol hp2 cl8
      ·
        have cl6 : legendreSym p (-35 : ℤ) = 1 := by
          calc
            _ = legendreSym p ((-1 : ℤ) * (5 : ℤ) * (7 : ℤ)) := rfl
            _ = _ := by simp only [legendreSym.mul, cminus, c5, c7] <;> norm_num
        exfalso
        apply edges6.2.2.1
        rw [jump6]
        exact square_of_symbol hp2 cl6
    ·
      have cl4 : legendreSym p (-11 : ℤ) = 1 := by
        calc
          _ = legendreSym p ((-1 : ℤ) * (11 : ℤ)) := rfl
          _ = _ := by simp only [legendreSym.mul, cminus, c11] <;> norm_num
      exfalso
      apply edges4.2.2.1
      rw [jump4]
      exact square_of_symbol hp2 cl4
  ·
    have cr4 : legendreSym p (7 : ℤ) = -1 := by
      calc
        _ = legendreSym p ((7 : ℤ)) := rfl
        _ = _ := by simp only [c7] <;> norm_num
    have fresh4 : scaled p (7 : ℤ) ∉
      ([0, -1, -4, -9, -2] : List ℤ).map (scaled p) :=
        not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have jump4 : f 5 = scaled p (7 : ℤ) := edges4.1 ⟨(scaled_square_iff hp2 _).mpr cr4, fresh4⟩
    have path5 := grows path4 (by decide +kernel) jump4
    have edges5 := next_moves (j := 5) (v := (7 : ℤ))
      (r := (18 : ℤ)) (l := (-4 : ℤ)) tail path5
      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
    have cr5 : legendreSym p (18 : ℤ) = 1 := by
      have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
      calc
        _ = legendreSym p ((3 : ℤ) ^ 2 * (2 : ℤ)) := rfl
        _ = _ := by simp only [legendreSym.mul, csquare, c2] <;> norm_num
    have jump5 : f 6 = scaled p (-4 : ℤ) := edges5.2.1 (Or.inl (square_of_symbol hp2 cr5))
    exfalso
    apply edges5.2.2.2
    rw [jump5]
    exact List.mem_map.mpr ⟨(-4 : ℤ), by decide +kernel, rfl⟩


/-- The smaller of the two admissible 27th positions in the second branch. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 20000 < p → p % 8 = 7 →
  ¬ ∃ f : ℕ → ZMod p, Tail p f ∧ f 23 = 444 ∧ f 27 = 820

/-- The larger of the two admissible 27th positions in the second branch. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 20000 < p → p % 8 = 7 →
  ¬ ∃ f : ℕ → ZMod p, Tail p f ∧ f 23 = 444 ∧ f 27 = 1244

theorem main : H1 → H2 → OMA.R_oeis_a329230_R1_H1_R1.H2 := by
  intro first second p prime large residue
  change ¬ ∃ f : ℕ → ZMod p, Tail p f ∧ f 23 = 444
  letI : Fact p.Prime := ⟨prime⟩
  rintro ⟨f,tail,position⟩
  by_cases small : p ≤ 20000
  · exact exhausted large small residue tail
  · have bound : 20000 < p := by omega
    rcases second_prefix bound residue tail position with landing | landing
    · exact first p prime bound residue ⟨f,tail,position,landing⟩
    · exact second p prime bound residue ⟨f,tail,position,landing⟩

end OMA.R_oeis_a329230_R1_H1_R1_H2_R1
