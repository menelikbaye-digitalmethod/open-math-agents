import OMAReductions.R_oeis_a329230_R1

/-!
The prime tail can land only on previously unvisited nonsquares, and it must
take the right jump whenever that jump is available. We replay this rule for
primes at most 500 with Euler's criterion. For larger primes, the short integer
prefixes below have no modular aliases in their range. Multiplicativity of the
Legendre symbol gives every allowable choice of direction in those prefixes.
-/

namespace OMA.R_oeis_a329230_R1_H1_R1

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

private theorem nonzero_of_small {p : ℕ} (hp : 500 < p) {v : ℤ}
    (hne : v ≠ 0) (hsmall : v.natAbs ≤ 300) : (v : ZMod p) ≠ 0 := by
  intro e
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp e
  have h := Int.natAbs_le_of_dvd_ne_zero hd hne
  simp at h
  omega

private theorem not_mem_of_small {p : ℕ} [Fact p.Prime] (hp : 500 < p)
    {v : ℤ} {s : List ℤ} (hv : -200 ≤ v ∧ v ≤ 300)
    (hs : ∀ a ∈ s, -200 ≤ a ∧ a ≤ 300) (fresh : v ∉ s) :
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

private theorem char_cases {p : ℕ} [Fact p.Prime] (hp : 500 < p) {v : ℤ}
    (hne : v ≠ 0) (hsmall : v.natAbs ≤ 300) :
    legendreSym p v = 1 ∨ legendreSym p v = -1 :=
  legendreSym.eq_one_or_neg_one p (nonzero_of_small hp hne hsmall)

private theorem char_square {p : ℕ} [Fact p.Prime] (hp : 500 < p) {v : ℤ}
    (hne : v ≠ 0) (hsmall : v.natAbs ≤ 300) : legendreSym p (v ^ 2) = 1 :=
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

private def available (p : ℕ) (s : List ℤ) (v : ℤ) : Bool :=
  decide ((scaledResidue p v) ^ (p / 2) % p = p - 1) &&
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
  simp [available, nonsquare_iff_euler hp, eq, x, scaledResidue_eq_val hpr,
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

private theorem finite_exhaustion (hundreds : Fin 5) : ∀ remainder : Fin 100,
    let p := hundreds.val * 100 + remainder.val
    7 < p → p % 4 = 3 → p.Prime → smallWalk p (min 23 (p / 2)) = none := by
  fin_cases hundreds <;> decide +kernel

private theorem small_no_tail {p : ℕ} [Fact p.Prime] (h7 : 7 < p) (hsmall : p ≤ 500)
    (hmod : p % 4 = 3) {f : ℕ → ZMod p} (tail : Tail p f) : False := by
  have hp : p < 500 := by omega
  have div : (p / 100) * 100 + p % 100 = p := by omega
  have hc := finite_exhaustion ⟨p / 100, by omega⟩ ⟨p % 100, by omega⟩
  change 7 < p / 100 * 100 + p % 100 → _ at hc
  simp only [div] at hc
  specialize hc h7 hmod (Fact.out : p.Prime)
  obtain ⟨s, hw, _, _⟩ := walk_represents (by omega : 2 < p) tail
    (min 23 (p / 2)) (min_le_right _ _)
  rw [hw] at hc
  contradiction


set_option maxHeartbeats 4000000 in
/-- When two is a nonresidue, the rules force a repeat or a square within 22 jumps. -/
private theorem no_tail_mod_eight_three {p : ℕ} [Fact p.Prime] (hp : 500 < p) {f : ℕ → ZMod p} (tail : Tail p f) (hmod : p % 8 = 3) : False := by
  have hp2 : 2 < p := by omega
  have cminus := sign_minus_one (p := p) (by omega : p % 4 = 3)
  have c2 := sign_two_negative hp2 hmod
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
  have cr1 : legendreSym p (2 : ℤ) = -1 := by
    calc
      _ = legendreSym p ((2 : ℤ)) := rfl
      _ = _ := by simp only [c2] <;> norm_num
  have fresh1 : scaled p (2 : ℤ) ∉
    ([0, -1] : List ℤ).map (scaled p) :=
      not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have jump1 : f 2 = scaled p (2 : ℤ) := edges1.1 ⟨(scaled_square_iff hp2 _).mpr cr1, fresh1⟩
  have path2 := grows path1 (by decide +kernel) jump1
  have edges2 := next_moves (j := 2) (v := (2 : ℤ))
    (r := (7 : ℤ)) (l := (-3 : ℤ)) tail path2
    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
  rcases char_cases hp (v := (7 : ℤ)) (by decide +kernel) (by decide +kernel) with c7 | c7
  ·
    have cr2 : legendreSym p (7 : ℤ) = 1 := by
      calc
        _ = legendreSym p ((7 : ℤ)) := rfl
        _ = _ := by simp only [c7] <;> norm_num
    have jump2 : f 3 = scaled p (-3 : ℤ) := edges2.2.1 (Or.inl (square_of_symbol hp2 cr2))
    rcases char_cases hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel) with c3 | c3
    ·
      have path3 := grows path2 (by decide +kernel) jump2
      have edges3 := next_moves (j := 3) (v := (-3 : ℤ))
        (r := (4 : ℤ)) (l := (-10 : ℤ)) tail path3
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
      have cr3 : legendreSym p (4 : ℤ) = 1 := by
        have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
        calc
          _ = legendreSym p ((2 : ℤ) ^ 2) := rfl
          _ = _ := by simp only [csquare] <;> norm_num
      have jump3 : f 4 = scaled p (-10 : ℤ) := edges3.2.1 (Or.inl (square_of_symbol hp2 cr3))
      rcases char_cases hp (v := (5 : ℤ)) (by decide +kernel) (by decide +kernel) with c5 | c5
      ·
        have cl3 : legendreSym p (-10 : ℤ) = 1 := by
          calc
            _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) * (5 : ℤ)) := rfl
            _ = _ := by simp only [legendreSym.mul, cminus, c2, c5] <;> norm_num
        exfalso
        apply edges3.2.2.1
        rw [jump3]
        exact square_of_symbol hp2 cl3
      ·
        have path4 := grows path3 (by decide +kernel) jump3
        have edges4 := next_moves (j := 4) (v := (-10 : ℤ))
          (r := (-1 : ℤ)) (l := (-19 : ℤ)) tail path4
          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
        have jump4 : f 5 = scaled p (-19 : ℤ) := edges4.2.1 (Or.inr (List.mem_map.mpr ⟨(-1 : ℤ), by decide +kernel, rfl⟩))
        rcases char_cases hp (v := (19 : ℤ)) (by decide +kernel) (by decide +kernel) with c19 | c19
        ·
          have path5 := grows path4 (by decide +kernel) jump4
          have edges5 := next_moves (j := 5) (v := (-19 : ℤ))
            (r := (-8 : ℤ)) (l := (-30 : ℤ)) tail path5
            (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
          have cr5 : legendreSym p (-8 : ℤ) = 1 := by
            have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
            calc
              _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) ^ 2 * (2 : ℤ)) := rfl
              _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2] <;> norm_num
          have jump5 : f 6 = scaled p (-30 : ℤ) := edges5.2.1 (Or.inl (square_of_symbol hp2 cr5))
          have path6 := grows path5 (by decide +kernel) jump5
          have edges6 := next_moves (j := 6) (v := (-30 : ℤ))
            (r := (-17 : ℤ)) (l := (-43 : ℤ)) tail path6
            (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
          rcases char_cases hp (v := (17 : ℤ)) (by decide +kernel) (by decide +kernel) with c17 | c17
          ·
            have cr6 : legendreSym p (-17 : ℤ) = -1 := by
              calc
                _ = legendreSym p ((-1 : ℤ) * (17 : ℤ)) := rfl
                _ = _ := by simp only [legendreSym.mul, cminus, c17] <;> norm_num
            have fresh6 : scaled p (-17 : ℤ) ∉
              ([0, -1, 2, -3, -10, -19, -30] : List ℤ).map (scaled p) :=
                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
            have jump6 : f 7 = scaled p (-17 : ℤ) := edges6.1 ⟨(scaled_square_iff hp2 _).mpr cr6, fresh6⟩
            have path7 := grows path6 (by decide +kernel) jump6
            have edges7 := next_moves (j := 7) (v := (-17 : ℤ))
              (r := (-2 : ℤ)) (l := (-32 : ℤ)) tail path7
              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
            have cr7 : legendreSym p (-2 : ℤ) = 1 := by
              calc
                _ = legendreSym p ((-1 : ℤ) * (2 : ℤ)) := rfl
                _ = _ := by simp only [legendreSym.mul, cminus, c2] <;> norm_num
            have jump7 : f 8 = scaled p (-32 : ℤ) := edges7.2.1 (Or.inl (square_of_symbol hp2 cr7))
            have cl7 : legendreSym p (-32 : ℤ) = 1 := by
              have csquare := char_square hp (v := (4 : ℤ)) (by decide +kernel) (by decide +kernel)
              calc
                _ = legendreSym p ((-1 : ℤ) * (4 : ℤ) ^ 2 * (2 : ℤ)) := rfl
                _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2] <;> norm_num
            exfalso
            apply edges7.2.2.1
            rw [jump7]
            exact square_of_symbol hp2 cl7
          ·
            have cr6 : legendreSym p (-17 : ℤ) = 1 := by
              calc
                _ = legendreSym p ((-1 : ℤ) * (17 : ℤ)) := rfl
                _ = _ := by simp only [legendreSym.mul, cminus, c17] <;> norm_num
            have jump6 : f 7 = scaled p (-43 : ℤ) := edges6.2.1 (Or.inl (square_of_symbol hp2 cr6))
            rcases char_cases hp (v := (43 : ℤ)) (by decide +kernel) (by decide +kernel) with c43 | c43
            ·
              have path7 := grows path6 (by decide +kernel) jump6
              have edges7 := next_moves (j := 7) (v := (-43 : ℤ))
                (r := (-28 : ℤ)) (l := (-58 : ℤ)) tail path7
                (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
              have cr7 : legendreSym p (-28 : ℤ) = -1 := by
                have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                calc
                  _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) ^ 2 * (7 : ℤ)) := rfl
                  _ = _ := by simp only [legendreSym.mul, cminus, csquare, c7] <;> norm_num
              have fresh7 : scaled p (-28 : ℤ) ∉
                ([0, -1, 2, -3, -10, -19, -30, -43] : List ℤ).map (scaled p) :=
                  not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
              have jump7 : f 8 = scaled p (-28 : ℤ) := edges7.1 ⟨(scaled_square_iff hp2 _).mpr cr7, fresh7⟩
              have path8 := grows path7 (by decide +kernel) jump7
              have edges8 := next_moves (j := 8) (v := (-28 : ℤ))
                (r := (-11 : ℤ)) (l := (-45 : ℤ)) tail path8
                (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
              rcases char_cases hp (v := (11 : ℤ)) (by decide +kernel) (by decide +kernel) with c11 | c11
              ·
                have cr8 : legendreSym p (-11 : ℤ) = -1 := by
                  calc
                    _ = legendreSym p ((-1 : ℤ) * (11 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, cminus, c11] <;> norm_num
                have fresh8 : scaled p (-11 : ℤ) ∉
                  ([0, -1, 2, -3, -10, -19, -30, -43, -28] : List ℤ).map (scaled p) :=
                    not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                have jump8 : f 9 = scaled p (-11 : ℤ) := edges8.1 ⟨(scaled_square_iff hp2 _).mpr cr8, fresh8⟩
                have path9 := grows path8 (by decide +kernel) jump8
                have edges9 := next_moves (j := 9) (v := (-11 : ℤ))
                  (r := (8 : ℤ)) (l := (-30 : ℤ)) tail path9
                  (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                have cr9 : legendreSym p (8 : ℤ) = -1 := by
                  have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                  calc
                    _ = legendreSym p ((2 : ℤ) ^ 2 * (2 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, csquare, c2] <;> norm_num
                have fresh9 : scaled p (8 : ℤ) ∉
                  ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11] : List ℤ).map (scaled p) :=
                    not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                have jump9 : f 10 = scaled p (8 : ℤ) := edges9.1 ⟨(scaled_square_iff hp2 _).mpr cr9, fresh9⟩
                have path10 := grows path9 (by decide +kernel) jump9
                have edges10 := next_moves (j := 10) (v := (8 : ℤ))
                  (r := (29 : ℤ)) (l := (-13 : ℤ)) tail path10
                  (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                rcases char_cases hp (v := (29 : ℤ)) (by decide +kernel) (by decide +kernel) with c29 | c29
                ·
                  have cr10 : legendreSym p (29 : ℤ) = 1 := by
                    calc
                      _ = legendreSym p ((29 : ℤ)) := rfl
                      _ = _ := by simp only [c29] <;> norm_num
                  have jump10 : f 11 = scaled p (-13 : ℤ) := edges10.2.1 (Or.inl (square_of_symbol hp2 cr10))
                  rcases char_cases hp (v := (13 : ℤ)) (by decide +kernel) (by decide +kernel) with c13 | c13
                  ·
                    have path11 := grows path10 (by decide +kernel) jump10
                    have edges11 := next_moves (j := 11) (v := (-13 : ℤ))
                      (r := (10 : ℤ)) (l := (-36 : ℤ)) tail path11
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have cr11 : legendreSym p (10 : ℤ) = 1 := by
                      calc
                        _ = legendreSym p ((2 : ℤ) * (5 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, c2, c5] <;> norm_num
                    have jump11 : f 12 = scaled p (-36 : ℤ) := edges11.2.1 (Or.inl (square_of_symbol hp2 cr11))
                    have path12 := grows path11 (by decide +kernel) jump11
                    have edges12 := next_moves (j := 12) (v := (-36 : ℤ))
                      (r := (-11 : ℤ)) (l := (-61 : ℤ)) tail path12
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have jump12 : f 13 = scaled p (-61 : ℤ) := edges12.2.1 (Or.inr (List.mem_map.mpr ⟨(-11 : ℤ), by decide +kernel, rfl⟩))
                    rcases char_cases hp (v := (61 : ℤ)) (by decide +kernel) (by decide +kernel) with c61 | c61
                    ·
                      have path13 := grows path12 (by decide +kernel) jump12
                      have edges13 := next_moves (j := 13) (v := (-61 : ℤ))
                        (r := (-34 : ℤ)) (l := (-88 : ℤ)) tail path13
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr13 : legendreSym p (-34 : ℤ) = -1 := by
                        calc
                          _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) * (17 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, cminus, c2, c17] <;> norm_num
                      have fresh13 : scaled p (-34 : ℤ) ∉
                        ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8, -13, -36, -61] : List ℤ).map (scaled p) :=
                          not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      have jump13 : f 14 = scaled p (-34 : ℤ) := edges13.1 ⟨(scaled_square_iff hp2 _).mpr cr13, fresh13⟩
                      have path14 := grows path13 (by decide +kernel) jump13
                      have edges14 := next_moves (j := 14) (v := (-34 : ℤ))
                        (r := (-5 : ℤ)) (l := (-63 : ℤ)) tail path14
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr14 : legendreSym p (-5 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((-1 : ℤ) * (5 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, cminus, c5] <;> norm_num
                      have jump14 : f 15 = scaled p (-63 : ℤ) := edges14.2.1 (Or.inl (square_of_symbol hp2 cr14))
                      have path15 := grows path14 (by decide +kernel) jump14
                      have edges15 := next_moves (j := 15) (v := (-63 : ℤ))
                        (r := (-32 : ℤ)) (l := (-94 : ℤ)) tail path15
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr15 : legendreSym p (-32 : ℤ) = 1 := by
                        have csquare := char_square hp (v := (4 : ℤ)) (by decide +kernel) (by decide +kernel)
                        calc
                          _ = legendreSym p ((-1 : ℤ) * (4 : ℤ) ^ 2 * (2 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2] <;> norm_num
                      have jump15 : f 16 = scaled p (-94 : ℤ) := edges15.2.1 (Or.inl (square_of_symbol hp2 cr15))
                      rcases char_cases hp (v := (47 : ℤ)) (by decide +kernel) (by decide +kernel) with c47 | c47
                      ·
                        have cl15 : legendreSym p (-94 : ℤ) = 1 := by
                          calc
                            _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) * (47 : ℤ)) := rfl
                            _ = _ := by simp only [legendreSym.mul, cminus, c2, c47] <;> norm_num
                        exfalso
                        apply edges15.2.2.1
                        rw [jump15]
                        exact square_of_symbol hp2 cl15
                      ·
                        have path16 := grows path15 (by decide +kernel) jump15
                        have edges16 := next_moves (j := 16) (v := (-94 : ℤ))
                          (r := (-61 : ℤ)) (l := (-127 : ℤ)) tail path16
                          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                        have jump16 : f 17 = scaled p (-127 : ℤ) := edges16.2.1 (Or.inr (List.mem_map.mpr ⟨(-61 : ℤ), by decide +kernel, rfl⟩))
                        rcases char_cases hp (v := (127 : ℤ)) (by decide +kernel) (by decide +kernel) with c127 | c127
                        ·
                          have path17 := grows path16 (by decide +kernel) jump16
                          have edges17 := next_moves (j := 17) (v := (-127 : ℤ))
                            (r := (-92 : ℤ)) (l := (-162 : ℤ)) tail path17
                            (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                          rcases char_cases hp (v := (23 : ℤ)) (by decide +kernel) (by decide +kernel) with c23 | c23
                          ·
                            have cr17 : legendreSym p (-92 : ℤ) = -1 := by
                              have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) ^ 2 * (23 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, csquare, c23] <;> norm_num
                            have fresh17 : scaled p (-92 : ℤ) ∉
                              ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8, -13, -36, -61, -34, -63, -94, -127] : List ℤ).map (scaled p) :=
                                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                            have jump17 : f 18 = scaled p (-92 : ℤ) := edges17.1 ⟨(scaled_square_iff hp2 _).mpr cr17, fresh17⟩
                            have path18 := grows path17 (by decide +kernel) jump17
                            have edges18 := next_moves (j := 18) (v := (-92 : ℤ))
                              (r := (-55 : ℤ)) (l := (-129 : ℤ)) tail path18
                              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                            have cr18 : legendreSym p (-55 : ℤ) = 1 := by
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (5 : ℤ) * (11 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, c5, c11] <;> norm_num
                            have jump18 : f 19 = scaled p (-129 : ℤ) := edges18.2.1 (Or.inl (square_of_symbol hp2 cr18))
                            have path19 := grows path18 (by decide +kernel) jump18
                            have edges19 := next_moves (j := 19) (v := (-129 : ℤ))
                              (r := (-90 : ℤ)) (l := (-168 : ℤ)) tail path19
                              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                            have cr19 : legendreSym p (-90 : ℤ) = -1 := by
                              have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (3 : ℤ) ^ 2 * (2 : ℤ) * (5 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2, c5] <;> norm_num
                            have fresh19 : scaled p (-90 : ℤ) ∉
                              ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8, -13, -36, -61, -34, -63, -94, -127, -92, -129] : List ℤ).map (scaled p) :=
                                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                            have jump19 : f 20 = scaled p (-90 : ℤ) := edges19.1 ⟨(scaled_square_iff hp2 _).mpr cr19, fresh19⟩
                            have path20 := grows path19 (by decide +kernel) jump19
                            have edges20 := next_moves (j := 20) (v := (-90 : ℤ))
                              (r := (-49 : ℤ)) (l := (-131 : ℤ)) tail path20
                              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                            have cr20 : legendreSym p (-49 : ℤ) = -1 := by
                              have csquare := char_square hp (v := (7 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (7 : ℤ) ^ 2) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, csquare] <;> norm_num
                            have fresh20 : scaled p (-49 : ℤ) ∉
                              ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8, -13, -36, -61, -34, -63, -94, -127, -92, -129, -90] : List ℤ).map (scaled p) :=
                                not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                            have jump20 : f 21 = scaled p (-49 : ℤ) := edges20.1 ⟨(scaled_square_iff hp2 _).mpr cr20, fresh20⟩
                            have path21 := grows path20 (by decide +kernel) jump20
                            have edges21 := next_moves (j := 21) (v := (-49 : ℤ))
                              (r := (-6 : ℤ)) (l := (-92 : ℤ)) tail path21
                              (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                            have cr21 : legendreSym p (-6 : ℤ) = 1 := by
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) * (3 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, c2, c3] <;> norm_num
                            have jump21 : f 22 = scaled p (-92 : ℤ) := edges21.2.1 (Or.inl (square_of_symbol hp2 cr21))
                            exfalso
                            apply edges21.2.2.2
                            rw [jump21]
                            exact List.mem_map.mpr ⟨(-92 : ℤ), by decide +kernel, rfl⟩
                          ·
                            have cr17 : legendreSym p (-92 : ℤ) = 1 := by
                              have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (2 : ℤ) ^ 2 * (23 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, csquare, c23] <;> norm_num
                            have jump17 : f 18 = scaled p (-162 : ℤ) := edges17.2.1 (Or.inl (square_of_symbol hp2 cr17))
                            have cl17 : legendreSym p (-162 : ℤ) = 1 := by
                              have csquare := char_square hp (v := (9 : ℤ)) (by decide +kernel) (by decide +kernel)
                              calc
                                _ = legendreSym p ((-1 : ℤ) * (9 : ℤ) ^ 2 * (2 : ℤ)) := rfl
                                _ = _ := by simp only [legendreSym.mul, cminus, csquare, c2] <;> norm_num
                            exfalso
                            apply edges17.2.2.1
                            rw [jump17]
                            exact square_of_symbol hp2 cl17
                        ·
                          have cl16 : legendreSym p (-127 : ℤ) = 1 := by
                            calc
                              _ = legendreSym p ((-1 : ℤ) * (127 : ℤ)) := rfl
                              _ = _ := by simp only [legendreSym.mul, cminus, c127] <;> norm_num
                          exfalso
                          apply edges16.2.2.1
                          rw [jump16]
                          exact square_of_symbol hp2 cl16
                    ·
                      have cl12 : legendreSym p (-61 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((-1 : ℤ) * (61 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, cminus, c61] <;> norm_num
                      exfalso
                      apply edges12.2.2.1
                      rw [jump12]
                      exact square_of_symbol hp2 cl12
                  ·
                    have cl10 : legendreSym p (-13 : ℤ) = 1 := by
                      calc
                        _ = legendreSym p ((-1 : ℤ) * (13 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, cminus, c13] <;> norm_num
                    exfalso
                    apply edges10.2.2.1
                    rw [jump10]
                    exact square_of_symbol hp2 cl10
                ·
                  have cr10 : legendreSym p (29 : ℤ) = -1 := by
                    calc
                      _ = legendreSym p ((29 : ℤ)) := rfl
                      _ = _ := by simp only [c29] <;> norm_num
                  have fresh10 : scaled p (29 : ℤ) ∉
                    ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8] : List ℤ).map (scaled p) :=
                      not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  have jump10 : f 11 = scaled p (29 : ℤ) := edges10.1 ⟨(scaled_square_iff hp2 _).mpr cr10, fresh10⟩
                  have path11 := grows path10 (by decide +kernel) jump10
                  have edges11 := next_moves (j := 11) (v := (29 : ℤ))
                    (r := (52 : ℤ)) (l := (6 : ℤ)) tail path11
                    (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                  rcases char_cases hp (v := (13 : ℤ)) (by decide +kernel) (by decide +kernel) with c13 | c13
                  ·
                    have cr11 : legendreSym p (52 : ℤ) = 1 := by
                      have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((2 : ℤ) ^ 2 * (13 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c13] <;> norm_num
                    have jump11 : f 12 = scaled p (6 : ℤ) := edges11.2.1 (Or.inl (square_of_symbol hp2 cr11))
                    have path12 := grows path11 (by decide +kernel) jump11
                    have edges12 := next_moves (j := 12) (v := (6 : ℤ))
                      (r := (31 : ℤ)) (l := (-19 : ℤ)) tail path12
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    rcases char_cases hp (v := (31 : ℤ)) (by decide +kernel) (by decide +kernel) with c31 | c31
                    ·
                      have cr12 : legendreSym p (31 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((31 : ℤ)) := rfl
                          _ = _ := by simp only [c31] <;> norm_num
                      have jump12 : f 13 = scaled p (-19 : ℤ) := edges12.2.1 (Or.inl (square_of_symbol hp2 cr12))
                      exfalso
                      apply edges12.2.2.2
                      rw [jump12]
                      exact List.mem_map.mpr ⟨(-19 : ℤ), by decide +kernel, rfl⟩
                    ·
                      have cr12 : legendreSym p (31 : ℤ) = -1 := by
                        calc
                          _ = legendreSym p ((31 : ℤ)) := rfl
                          _ = _ := by simp only [c31] <;> norm_num
                      have fresh12 : scaled p (31 : ℤ) ∉
                        ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8, 29, 6] : List ℤ).map (scaled p) :=
                          not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      have jump12 : f 13 = scaled p (31 : ℤ) := edges12.1 ⟨(scaled_square_iff hp2 _).mpr cr12, fresh12⟩
                      have path13 := grows path12 (by decide +kernel) jump12
                      have edges13 := next_moves (j := 13) (v := (31 : ℤ))
                        (r := (58 : ℤ)) (l := (4 : ℤ)) tail path13
                        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                      have cr13 : legendreSym p (58 : ℤ) = 1 := by
                        calc
                          _ = legendreSym p ((2 : ℤ) * (29 : ℤ)) := rfl
                          _ = _ := by simp only [legendreSym.mul, c2, c29] <;> norm_num
                      have jump13 : f 14 = scaled p (4 : ℤ) := edges13.2.1 (Or.inl (square_of_symbol hp2 cr13))
                      have cl13 : legendreSym p (4 : ℤ) = 1 := by
                        have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                        calc
                          _ = legendreSym p ((2 : ℤ) ^ 2) := rfl
                          _ = _ := by simp only [csquare] <;> norm_num
                      exfalso
                      apply edges13.2.2.1
                      rw [jump13]
                      exact square_of_symbol hp2 cl13
                  ·
                    have cr11 : legendreSym p (52 : ℤ) = -1 := by
                      have csquare := char_square hp (v := (2 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((2 : ℤ) ^ 2 * (13 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c13] <;> norm_num
                    have fresh11 : scaled p (52 : ℤ) ∉
                      ([0, -1, 2, -3, -10, -19, -30, -43, -28, -11, 8, 29] : List ℤ).map (scaled p) :=
                        not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    have jump11 : f 12 = scaled p (52 : ℤ) := edges11.1 ⟨(scaled_square_iff hp2 _).mpr cr11, fresh11⟩
                    have path12 := grows path11 (by decide +kernel) jump11
                    have edges12 := next_moves (j := 12) (v := (52 : ℤ))
                      (r := (77 : ℤ)) (l := (27 : ℤ)) tail path12
                      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
                    have cr12 : legendreSym p (77 : ℤ) = 1 := by
                      calc
                        _ = legendreSym p ((7 : ℤ) * (11 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, c7, c11] <;> norm_num
                    have jump12 : f 13 = scaled p (27 : ℤ) := edges12.2.1 (Or.inl (square_of_symbol hp2 cr12))
                    have cl12 : legendreSym p (27 : ℤ) = 1 := by
                      have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                      calc
                        _ = legendreSym p ((3 : ℤ) ^ 2 * (3 : ℤ)) := rfl
                        _ = _ := by simp only [legendreSym.mul, csquare, c3] <;> norm_num
                    exfalso
                    apply edges12.2.2.1
                    rw [jump12]
                    exact square_of_symbol hp2 cl12
              ·
                have cr8 : legendreSym p (-11 : ℤ) = 1 := by
                  calc
                    _ = legendreSym p ((-1 : ℤ) * (11 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, cminus, c11] <;> norm_num
                have jump8 : f 9 = scaled p (-45 : ℤ) := edges8.2.1 (Or.inl (square_of_symbol hp2 cr8))
                have cl8 : legendreSym p (-45 : ℤ) = 1 := by
                  have csquare := char_square hp (v := (3 : ℤ)) (by decide +kernel) (by decide +kernel)
                  calc
                    _ = legendreSym p ((-1 : ℤ) * (3 : ℤ) ^ 2 * (5 : ℤ)) := rfl
                    _ = _ := by simp only [legendreSym.mul, cminus, csquare, c5] <;> norm_num
                exfalso
                apply edges8.2.2.1
                rw [jump8]
                exact square_of_symbol hp2 cl8
            ·
              have cl6 : legendreSym p (-43 : ℤ) = 1 := by
                calc
                  _ = legendreSym p ((-1 : ℤ) * (43 : ℤ)) := rfl
                  _ = _ := by simp only [legendreSym.mul, cminus, c43] <;> norm_num
              exfalso
              apply edges6.2.2.1
              rw [jump6]
              exact square_of_symbol hp2 cl6
        ·
          have cl4 : legendreSym p (-19 : ℤ) = 1 := by
            calc
              _ = legendreSym p ((-1 : ℤ) * (19 : ℤ)) := rfl
              _ = _ := by simp only [legendreSym.mul, cminus, c19] <;> norm_num
          exfalso
          apply edges4.2.2.1
          rw [jump4]
          exact square_of_symbol hp2 cl4
    ·
      have cl2 : legendreSym p (-3 : ℤ) = 1 := by
        calc
          _ = legendreSym p ((-1 : ℤ) * (3 : ℤ)) := rfl
          _ = _ := by simp only [legendreSym.mul, cminus, c3] <;> norm_num
      exfalso
      apply edges2.2.2.1
      rw [jump2]
      exact square_of_symbol hp2 cl2
  ·
    have cr2 : legendreSym p (7 : ℤ) = -1 := by
      calc
        _ = legendreSym p ((7 : ℤ)) := rfl
        _ = _ := by simp only [c7] <;> norm_num
    have fresh2 : scaled p (7 : ℤ) ∉
      ([0, -1, 2] : List ℤ).map (scaled p) :=
        not_mem_of_small hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have jump2 : f 3 = scaled p (7 : ℤ) := edges2.1 ⟨(scaled_square_iff hp2 _).mpr cr2, fresh2⟩
    have path3 := grows path2 (by decide +kernel) jump2
    have edges3 := next_moves (j := 3) (v := (7 : ℤ))
      (r := (14 : ℤ)) (l := (0 : ℤ)) tail path3
      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)
    have cr3 : legendreSym p (14 : ℤ) = 1 := by
      calc
        _ = legendreSym p ((2 : ℤ) * (7 : ℤ)) := rfl
        _ = _ := by simp only [legendreSym.mul, c2, c7] <;> norm_num
    have jump3 : f 4 = scaled p (0 : ℤ) := edges3.2.1 (Or.inl (square_of_symbol hp2 cr3))
    exfalso
    apply edges3.2.2.2
    rw [jump3]
    exact List.mem_map.mpr ⟨(0 : ℤ), by decide +kernel, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The other residue class has only two possible positions after the 23rd jump. -/
private theorem prefix_mod_eight_seven {p : ℕ} [Fact p.Prime] (hp : 500 < p) {f : ℕ → ZMod p} (tail : Tail p f) (hmod : p % 8 = 7) :
    f 23 = (1116 : ZMod p) ∨ f 23 = (444 : ZMod p) := by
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
                        apply Or.inr
                        calc
                          f 23 = scaled p (111 : ℤ) := path23 23 (by decide +kernel)
                          _ = 444 := by norm_num [scaled]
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
                        apply Or.inl
                        calc
                          f 23 = scaled p (279 : ℤ) := path23 23 (by decide +kernel)
                          _ = 1116 := by norm_num [scaled]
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

/-- A large prime in the surviving class, with the first possible 23rd position. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 500 < p → p % 8 = 7 →
    ¬ ∃ f : ℕ → ZMod p, Tail p f ∧ f 23 = 1116

/-- A large prime in the surviving class, with the other possible 23rd position. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 500 < p → p % 8 = 7 →
    ¬ ∃ f : ℕ → ZMod p, Tail p f ∧ f 23 = 444

theorem main : H1 → H2 → OMA.R_oeis_a329230_R1.H1 := by
  intro h1 h2 p pp h7 h4
  letI : Fact p.Prime := ⟨pp⟩
  rintro ⟨f, h⟩
  have tail : Tail p f := h
  by_cases small : p ≤ 500
  · exact small_no_tail h7 small h4 tail
  have large : 500 < p := by omega
  rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with hm | hm
  · exact no_tail_mod_eight_three large tail hm
  · rcases prefix_mod_eight_seven large tail hm with e1 | e2
    · exact h1 p pp large hm ⟨f, tail, e1⟩
    · exact h2 p pp large hm ⟨f, tail, e2⟩

end OMA.R_oeis_a329230_R1_H1_R1
