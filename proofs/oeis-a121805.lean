import OMAStatements.S_oeis_a121805

/-!
# Decimal comma-sequence termination

Dougherty-Bliss and Ter-Saakov, *The Comma Sequence is Finite in Other Bases*,
Journal of Integer Sequences 28 (2025), Article 25.5.5, prove termination in bases 3
through 633. The proof here specializes the acceleration to base 10. It synchronizes
each infinite trajectory at a power of ten with phase zero, then replays the 100
possible boundary offsets in the Lean kernel.
-/
namespace CommaDecimal

open OMA.S_oeis_a121805

private theorem getLastD_eq_getLast {α : Type} {xs : List α} (a : α) (h : xs ≠ []) :
    xs.getLastD a = xs.getLast h := by
  cases xs with
  | nil => contradiction
  | cons x xs => rw [List.getLastD_cons, List.getLast_eq_getLastD]

private theorem leading_eq {k d x : ℕ} (hd : 1 ≤ d) (hd' : d < 10)
    (hl : d * 10 ^ k ≤ x) (hu : x < (d + 1) * 10 ^ k) :
    leadingDigit x = d := by
  induction k generalizing x with
  | zero =>
      simp only [pow_zero, mul_one] at hl hu
      have hxd : x = d := by omega
      rw [hxd, leadingDigit, Nat.digits_of_lt 10 d (by omega) hd']
      rfl
  | succ k ih =>
      have hlow : d * 10 ^ k ≤ x / 10 := by
        rw [Nat.le_div_iff_mul_le (by decide)]
        simpa only [pow_succ, Nat.mul_assoc] using hl
      have hhigh : x / 10 < (d + 1) * 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa only [pow_succ, Nat.mul_assoc] using hu
      have hquot : x / 10 ≠ 0 := by
        have hp : 0 < d * 10 ^ k := by positivity
        omega
      have hx : x ≠ 0 := by omega
      unfold leadingDigit
      rw [getLastD_eq_getLast 0 (Nat.digits_ne_nil_iff_ne_zero.mpr hx),
        Nat.digits_getLast x (by decide : 1 < (10 : ℕ)) _
          (Nat.digits_ne_nil_iff_ne_zero.mpr hquot),
        ← getLastD_eq_getLast 0]
      exact ih hlow hhigh

theorem leading_pos {x : ℕ} (hx : 0 < x) : 0 < leadingDigit x := by
  unfold leadingDigit
  rw [getLastD_eq_getLast 0 (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')]
  exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne')

theorem next_bounds {x y : ℕ} (hx : 0 < x) (h : commaNext x = some y) :
    x < y ∧ y ≤ x + 99 := by
  unfold commaNext at h
  cases hf : (List.range 10).find?
      (fun d => decide (leadingDigit (x + 10 * (x % 10) + d) = d)) with
  | none => simp [hf] at h
  | some d =>
      have hm := List.mem_of_find?_eq_some hf
      have hd : d < 10 := List.mem_range.mp hm
      have hh := List.find?_some hf
      have hd0 : 0 < d := by
        have hl : leadingDigit (x + 10 * (x % 10) + d) = d := of_decide_eq_true hh
        rw [← hl]
        exact leading_pos (by omega)
      simp [hf] at h
      have := Nat.mod_lt x (by decide : 0 < (10 : ℕ))
      omega

private def rawStep (d x : ℕ) : ℕ :=
  x + 10 * (x % 10) + d

private def rawIter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => rawStep d (rawIter d t x)

private theorem rawIter_le {d t u x : ℕ} (h : t ≤ u) :
    rawIter d t x ≤ rawIter d u x := by
  induction u with
  | zero => have : t = 0 := by omega
            simp [this]
  | succ u ih =>
      obtain ht | ht := Nat.lt_or_eq_of_le h
      · exact (ih (Nat.lt_succ_iff.mp ht)).trans (by simp only [rawIter, rawStep]; omega)
      · rw [ht]

private theorem rawIter_add (d t u x : ℕ) :
    rawIter d (t + u) x = rawIter d u (rawIter d t x) := by
  induction u with
  | zero => rfl
  | succ u ih =>
      change rawStep d (rawIter d (t + u) x) = rawStep d (rawIter d u (rawIter d t x))
      rw [ih]

private theorem rawIter_shift (d t x m : ℕ) :
    rawIter d t (x + 10 * m) = rawIter d t x + 10 * m := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [rawIter, ih, rawStep]
      have hm (a : ℕ) : (a + 10 * m) % 10 = a % 10 := by simp [Nat.add_mod]
      rw [hm]
      omega

private theorem rawIter_mod (d t x : ℕ) :
    rawIter d t x % 10 = (x % 10 + t * d) % 10 := by
  induction t with
  | zero => simp [rawIter]
  | succ t ih =>
      have stepMod (a : ℕ) : (a + 10 * (a % 10) + d) % 10 = (a % 10 + d) % 10 := by
        rw [Nat.add_mod (a + 10 * (a % 10)) d, Nat.add_mod a (10 * (a % 10))]
        simp
      rw [rawIter, rawStep, stepMod, ih, Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.mod_add_mod _ _ _

private def delta (d r : ℕ) : ℕ := rawIter d 10 r - r

private theorem delta_info (d : Fin 9) (r : Fin 10) :
    let z := delta (d.val + 1) r.val
    300 ≤ z ∧ z ≤ 700 ∧ (10 : ℕ)^929 % z = (10 : ℕ)^5 % z := by
  exact (show ∀ (d : Fin 9) (r : Fin 10), let z := delta (d.val + 1) r.val
                300 ≤ z ∧ z ≤ 700 ∧ (10 : ℕ)^929 % z = (10 : ℕ)^5 % z from by
    decide +kernel) d r

private theorem delta_specs {d r : ℕ} (hd : 1 ≤ d) (hd' : d < 10) (hr : r < 10) :
    let z := delta d r
    300 ≤ z ∧ z ≤ 700 ∧ (10 : ℕ)^929 ≡ (10 : ℕ)^5 [MOD z] := by
  have h := delta_info ⟨d - 1, by omega⟩ ⟨r, hr⟩
  have hd1 : d - 1 + 1 = d := by omega
  simpa only [hd1, Nat.ModEq] using h

private theorem rawCycle_once (d x : ℕ) :
    rawIter d 10 x = x + delta d (x % 10) := by
  have ht := rawIter_shift d 10 (x % 10) (x / 10)
  rw [Nat.mod_add_div] at ht
  have hl : x % 10 ≤ rawIter d 10 (x % 10) :=
    rawIter_le (t := 0) (by decide)
  unfold delta
  have hx := Nat.mod_add_div x 10
  omega

private theorem rawCycle_mod (d x : ℕ) : rawIter d 10 x % 10 = x % 10 := by
  rw [rawIter_mod]
  simp [Nat.add_mod]

private theorem rawCycle (d q x : ℕ) :
    rawIter d (10 * q) x = x + q * delta d (x % 10) ∧
      rawIter d (10 * q) x % 10 = x % 10 := by
  induction q with
  | zero => simp [rawIter]
  | succ q ih =>
      rw [Nat.mul_succ, rawIter_add]
      constructor
      · rw [rawCycle_once, ih.2, ih.1, Nat.succ_mul, Nat.add_assoc]
      · rw [rawCycle_mod, ih.2]

private theorem pow_period {z : ℕ} (period : (10 : ℕ)^929 ≡ (10 : ℕ)^5 [MOD z])
    (q t : ℕ) : (10 : ℕ)^(5 + 924 * q + t) ≡ (10 : ℕ)^(5 + t) [MOD z] := by
  induction q with
  | zero => simpa using (Nat.ModEq.refl (n := z) ((10 : ℕ) ^ (5 + t)))
  | succ q ih =>
      have h1 : 5 + 924 * (q + 1) + t = 929 + (924 * q + t) := by omega
      have h2 : 5 + 924 * q + t = 5 + (924 * q + t) := by omega
      rw [h1, pow_add]
      exact (period.mul_right _).trans (by rw [← pow_add, ← h2]; exact ih)

private def phase (k : ℕ) : ℕ := (k - 5) % 924

private theorem pow_phase {z k : ℕ} (hk : 5 ≤ k)
    (period : (10 : ℕ)^929 ≡ (10 : ℕ)^5 [MOD z]) :
    (10 : ℕ)^k ≡ (10 : ℕ)^(phase k + 5) [MOD z] := by
  have he := Nat.mod_add_div (k - 5) 924
  have hk' : k = 5 + 924 * ((k - 5) / 924) + (k - 5) % 924 := by omega
  have h := pow_period period ((k - 5) / 924) ((k - 5) % 924)
  rw [← hk'] at h
  simpa only [phase, Nat.add_comm 5] using h

private def newDigit (d : ℕ) : ℕ := if d = 9 then 1 else d + 1

private def newExponent (d k : ℕ) : ℕ := if d = 9 then k + 1 else k

private theorem power_large {k : ℕ} (hk : 5 ≤ k) : 100000 ≤ (10 : ℕ)^k := by
  exact Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hk

private theorem power_mod10 {k : ℕ} (hk : 5 ≤ k) : (10 : ℕ)^k % 10 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  simp

private theorem boundary_eq (d k : ℕ) (hd' : d < 10) :
    (d + 1) * 10 ^ k = newDigit d * 10 ^ (newExponent d k) := by
  by_cases h : d = 9
  · subst d
    simp [newDigit, newExponent, pow_succ, Nat.mul_comm]
  · simp [newDigit, newExponent, h]

private theorem newDigit_range {d : ℕ} (hd : 1 ≤ d) (hd' : d < 10) :
    1 ≤ newDigit d ∧ newDigit d < 10 := by
  unfold newDigit
  split <;> omega

private theorem newExponent_ge (d k : ℕ) : k ≤ newExponent d k := by
  unfold newExponent
  split <;> omega

end CommaDecimal
namespace CommaDecimal

open OMA.S_oeis_a121805

private theorem exact_safe {d k x : ℕ} (hd : 1 ≤ d) (hd' : d < 10)
    (hlo : d * 10 ^ k ≤ x) (hhi : x + 99 < (d + 1) * 10 ^ k) :
    commaNext x = some (rawStep d x) := by
  unfold commaNext
  have he : (List.range 10).find?
      (fun y => decide (leadingDigit (x + 10 * (x % 10) + y) = y)) =
      (List.range 10).find? (fun y => decide (d = y)) := by
    apply List.find?_congr
    intro y hy
    have hy' := List.mem_range.mp hy
    have hx := Nat.mod_lt x (by decide : 0 < (10 : ℕ))
    rw [leading_eq hd hd' (by omega : d * 10 ^ k ≤ x + 10 * (x % 10) + y)
      (by omega : x + 10 * (x % 10) + y < (d + 1) * 10 ^ k)]
  rw [he]
  have hf : (List.range 10).find? (fun y => decide (d = y)) = some d := by
    interval_cases d <;> decide
  rw [hf]
  rfl

private def Follows (v : ℕ → ℕ) : Prop :=
  ∀ i, commaNext (v i) = some (v (i + 1))

private theorem skip_safe {v : ℕ → ℕ} (hv : Follows v) (i : ℕ)
    {d k t : ℕ} (hd : 1 ≤ d) (hd' : d < 10)
    (hlo : d * 10 ^ k ≤ v i) (hhi : rawIter d t (v i) + 100 ≤ (d + 1) * 10 ^ k) :
    v (i + t) = rawIter d t (v i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hstep : rawIter d t (v i) ≤ rawIter d (t + 1) (v i) :=
        rawIter_le (by omega)
      have heq := ih (by omega)
      have hstart : v i ≤ rawIter d t (v i) := rawIter_le (t := 0) (Nat.zero_le t)
      have hsafe := exact_safe hd hd' (k := k) (x := rawIter d t (v i))
        (by omega) (by omega)
      have hn := hv (i + t)
      rw [heq, hsafe] at hn
      exact Option.some.inj hn.symm

/-- An exact relative step, with the distance to the next leading-digit boundary as input. -/
private def nearInc (d gap : ℕ) : Option ℕ :=
  let m := 10 * ((10 - gap % 10) % 10)
  ((List.range 10).find? fun y =>
    (if m + y < gap then d else newDigit d) = y).map fun y => m + y

private theorem remainder_at_boundary {x gap B : ℕ} (h : x + gap = B) (hb : B % 10 = 0) :
    x % 10 = (10 - gap % 10) % 10 := by
  have hh := congrArg (· % 10) h
  rw [Nat.add_mod, hb] at hh
  have hx := Nat.mod_lt x (by decide : 0 < (10 : ℕ))
  have hg := Nat.mod_lt gap (by decide : 0 < (10 : ℕ))
  omega

private theorem exact_near {d k x gap : ℕ} (hd : 1 ≤ d) (hd' : d < 10)
    (hk : 5 ≤ k) (hlo : d * 10 ^ k ≤ x) (hg : 0 < gap)
    (he : x + gap = (d + 1) * 10 ^ k) :
    commaNext x = (nearInc d gap).map (x + ·) := by
  have hb : ((d + 1) * 10 ^ k) % 10 = 0 := by
    rw [Nat.mul_mod, power_mod10 hk]
    simp
  have hr := remainder_at_boundary he hb
  have he' := boundary_eq d k hd'
  have hnext := newDigit_range hd hd'
  have hs := power_large (hk.trans (newExponent_ge d k))
  unfold commaNext nearInc
  rw [Option.map_map]
  have hpred : (List.range 10).find?
      (fun y => decide (leadingDigit (x + 10 * (x % 10) + y) = y)) =
      (List.range 10).find?
      (fun y => decide ((if 10 * ((10 - gap % 10) % 10) + y < gap
        then d else newDigit d) = y)) := by
    apply List.find?_congr
    intro y hy
    have hy' := List.mem_range.mp hy
    have hx := Nat.mod_lt x (by decide : 0 < (10 : ℕ))
    rw [← hr]
    split
    · rename_i hs'
      rw [leading_eq hd hd' (k := k) (by omega) (by omega)]
    · rename_i hs'
      rw [leading_eq hnext.1 hnext.2 (k := newExponent d k) (by omega) (by
        rw [Nat.add_mul, one_mul]
        omega)]
  rw [hpred]
  simp only [← hr, Nat.add_assoc]
  rfl

private def within (d : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, gap =>
    (nearInc d gap).bind fun inc =>
      if gap ≤ inc then some (inc - gap) else within d fuel (gap - inc)

private theorem within_follows {v : ℕ → ℕ} (hv : Follows v)
    {d k fuel gap : ℕ} (hd : 1 ≤ d) (hd' : d < 10) (hk : 5 ≤ k)
    (hg : 0 < gap) (hf : gap ≤ fuel) (i : ℕ)
    (hlo : d * 10 ^ k ≤ v i) (he : v i + gap = (d + 1) * 10 ^ k) :
    ∃ off j, within d fuel gap = some off ∧ off < 100 ∧
      v j = (d + 1) * 10 ^ k + off := by
  induction fuel generalizing gap i with
  | zero => omega
  | succ fuel ih =>
      have hn := hv i
      rw [exact_near hd hd' hk hlo hg he] at hn
      cases ht : nearInc d gap with
      | none => simp [ht] at hn
      | some inc =>
          have hv' : v i + inc = v (i + 1) := by simpa [ht] using hn
          have hp : 0 < v i := by
            have hmul : 0 < d * 10 ^ k := by positivity
            omega
          have hi := next_bounds hp (hv i)
          by_cases hc : gap ≤ inc
          · refine ⟨inc - gap, i + 1, ?_, by omega, by omega⟩
            simp [within, ht, hc]
          · obtain ⟨off, j, hw, hb, hval⟩ := ih (gap := gap - inc)
              (by omega) (by omega) (i + 1) (by omega) (by omega)
            exact ⟨off, j, by simp [within, ht, hc, hw], hb, hval⟩

private structure State where
  digit : ℕ
  phase : ℕ
  offset : ℕ

private def shortGap (d t off : ℕ) : ℕ :=
  let z := delta d (off % 10)
  100 + ((10 ^ (t + 5) % z + z - (off + 100)) % z)

private def compressed (s : State) : Option State :=
  (within s.digit 800 (shortGap s.digit s.phase s.offset)).map fun off =>
    ⟨newDigit s.digit, (if s.digit = 9 then (s.phase + 1) % 924 else s.phase), off⟩

private theorem phase_succ {k : ℕ} (hk : 5 ≤ k) :
    phase (k + 1) = (phase k + 1) % 924 := by
  unfold phase
  have he : k + 1 - 5 = k - 5 + 1 := by omega
  rw [he, Nat.mod_add_mod]

private theorem shortGap_correct {d k off : ℕ}
    (hd : 1 ≤ d) (hd' : d < 10) (hk : 5 ≤ k) (ho : off < 100) :
    let z := delta d (off % 10)
    shortGap d (phase k) off = 100 + ((10 ^ k - (off + 100)) % z) := by
  dsimp only [shortGap]
  let z := delta d (off % 10)
  have hs := delta_specs hd hd' (Nat.mod_lt off (by decide : 0 < (10 : ℕ)))
  have hp := pow_phase hk hs.2.2
  have ha := (Nat.mod_modEq (10 ^ (phase k + 5)) z).trans hp.symm
  have hmod : 10 ^ (phase k + 5) % z + z ≡ 10 ^ k [MOD z] := by
    simpa only [Nat.add_zero] using (ha.add (show z ≡ 0 [MOD z] by simp [Nat.ModEq]))
  have hz : 300 ≤ z := hs.1
  have hlarge := power_large hk
  have hb := Nat.ModEq.sub_right
    (a := off + 100) (b := 10 ^ (phase k + 5) % z + z) (c := 10 ^ k)
    (by omega) (by omega) hmod
  rw [show (10 ^ (phase k + 5) % z + z - (off + 100)) % z =
      (10 ^ k - (off + 100)) % z from hb]

private theorem compressed_follows {v : ℕ → ℕ} (hv : Follows v)
    {d k off : ℕ} (hd : 1 ≤ d) (hd' : d < 10) (hk : 5 ≤ k) (ho : off < 100)
    (i : ℕ) (hval : v i = d * 10 ^ k + off) :
    ∃ (off' j : ℕ), off' < 100 ∧
      v j = newDigit d * 10 ^ (newExponent d k) + off' ∧
      compressed ⟨d, phase k, off⟩ = some ⟨newDigit d, phase (newExponent d k), off'⟩ := by
  let z := delta d (off % 10)
  let rem := (10 ^ k - (off + 100)) % z
  let q := (10 ^ k - (off + 100)) / z
  have hlarge := power_large hk
  have hz := delta_specs hd hd' (Nat.mod_lt off (by decide : 0 < (10 : ℕ)))
  have hzlo : 300 ≤ z := hz.1
  have hzhi : z ≤ 700 := hz.2.1
  have hdecomp : rem + z * q = 10 ^ k - (off + 100) := Nat.mod_add_div _ _
  have hlast : v i % 10 = off % 10 := by
    rw [hval, Nat.add_mod, Nat.mul_mod, power_mod10 hk]
    simp
  have hcycle : rawIter d (10 * q) (v i) = v i + q * z := by
    rw [(rawCycle d q (v i)).1, hlast]
  have hb : (d + 1) * 10 ^ k = d * 10 ^ k + 10 ^ k := by rw [Nat.add_mul, one_mul]
  have hlo : d * 10 ^ k ≤ v i := by omega
  have herr : v i + q * z + (100 + rem) = (d + 1) * 10 ^ k := by
    rw [Nat.mul_comm z q] at hdecomp
    omega
  have hhi : rawIter d (10 * q) (v i) + 100 ≤ (d + 1) * 10 ^ k := by
    rw [hcycle]
    omega
  have hsafe := skip_safe hv i hd hd' hlo hhi
  rw [hcycle] at hsafe
  have hrem : rem < z := Nat.mod_lt _ (by omega)
  obtain ⟨off', j, hw, hof, hj⟩ := within_follows hv hd hd' hk
    (gap := 100 + rem) (fuel := 800) (by omega) (by omega) (i + 10 * q)
    (by omega) (by omega)
  refine ⟨off', j, hof, by rwa [← boundary_eq d k hd'], ?_⟩
  have hs : shortGap d (phase k) off = 100 + rem := shortGap_correct hd hd' hk ho
  have hnext : phase (newExponent d k) =
      if d = 9 then (phase k + 1) % 924 else phase k := by
    by_cases he : d = 9 <;> simp [newExponent, he, phase_succ hk]
  simp [compressed, hs, hw, hnext]

end CommaDecimal
namespace CommaDecimal

open OMA.S_oeis_a121805

private def survives : ℕ → State → Bool
  | 0, _ => true
  | fuel + 1, s =>
    match compressed s with
    | none => false
    | some t => survives fuel t

private theorem survives_follows {v : ℕ → ℕ} (hv : Follows v) (fuel : ℕ)
    {d k off : ℕ} (hd : 1 ≤ d) (hd' : d < 10) (hk : 5 ≤ k) (ho : off < 100)
    (i : ℕ) (hi : v i = d * 10 ^ k + off) :
    survives fuel ⟨d, phase k, off⟩ = true := by
  induction fuel generalizing d k off i with
  | zero => rfl
  | succ fuel ih =>
      obtain ⟨off', j, hj0, hj, hc⟩ := compressed_follows hv hd hd' hk ho i hi
      have hdNew := newDigit_range hd hd'
      have ht := ih hdNew.1 hdNew.2 (hk.trans (newExponent_ge d k)) hj0 j hj
      change (match compressed ⟨d, phase k, off⟩ with
        | none => false
        | some u => survives fuel u) = true
      exact (congrArg (fun
        | none => false
        | some u => survives fuel u) hc).trans ht

private theorem lt_pow_ten (n : ℕ) : n < (10 : ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem synchronized {v : ℕ → ℕ} (hv : Follows v) (h0 : 0 < v 0) :
    ∃ k off i, 5 ≤ k ∧ phase k = 0 ∧ off < 100 ∧ v i = 1 * 10 ^ k + off := by
  have hvpos (n : ℕ) : n < v n := by
    induction n with
    | zero => exact h0
    | succ n ih => have hn := next_bounds (by omega) (hv n)
                   omega
  let k := 5 + 924 * (v 0 + 1)
  let B : ℕ := 10 ^ k
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hk0 : phase k = 0 := by simp [phase, k]
  have hB : v 0 < B := by
    have hn := lt_pow_ten k
    have hkn : v 0 ≤ k := by dsimp [k]; omega
    exact hkn.trans_lt hn
  have cross : ∃ i, B ≤ v i := ⟨B, (hvpos B).le⟩
  let i := Nat.find cross
  have hi : B ≤ v i := Nat.find_spec cross
  have hi0 : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    rw [this] at hi
    omega
  have hprev : v (i - 1) < B := by
    exact Nat.lt_of_not_ge (Nat.find_min cross (by omega : i - 1 < i))
  have hstep := next_bounds (by have := hvpos (i - 1); omega) (hv (i - 1))
  have hidx : i - 1 + 1 = i := by omega
  rw [hidx] at hstep
  refine ⟨k, v i - B, i, hk, hk0, by omega, ?_⟩
  rw [one_mul]
  change v i = B + (v i - B)
  omega

theorem termination_of_certificate
    (dead : ∀ off : ℕ, off < 100 → survives 288 ⟨1, 0, off⟩ = false)
    (s : ℕ) (hs : 0 < s) : ∃ n : ℕ, commaSeq s n = none := by
  by_contra! h
  let v : ℕ → ℕ := fun i => (commaSeq s i).getD 0
  have hv (i : ℕ) : commaSeq s i = some (v i) := by
    cases he : commaSeq s i with
    | none => exact (h i he).elim
    | some a => simp [v, he]
  have follows : Follows v := by
    intro i
    have he := hv (i + 1)
    rw [commaSeq, hv i] at he
    exact he
  have hzero : 0 < v 0 := hs
  obtain ⟨k, off, i, hk, hp, hf, hi⟩ := synchronized follows hzero
  have alive := survives_follows follows 288 (by decide) (by decide) hk hf i hi
  have alive' : survives 288 ⟨1, 0, off⟩ = true := hp ▸ alive
  exact Bool.noConfusion ((dead off hf).symm.trans alive')

end CommaDecimal
namespace CommaDecimal

/-- Replay a band of ten possible offsets using the exact compressed rule. -/
private def allDead (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => !survives 288 ⟨1, 0, lo + n⟩ && allDead lo n

private theorem allDead_sound {lo n off : ℕ} (h : allDead lo n = true)
    (hl : lo ≤ off) (hu : off < lo + n) :
    survives 288 ⟨1, 0, off⟩ = false := by
  induction n with
  | zero => omega
  | succ n ih =>
      change (!survives 288 ⟨1, 0, lo + n⟩ && allDead lo n) = true at h
      have hterms := Bool.and_eq_true_iff.mp h
      by_cases he : off = lo + n
      · subst off
        cases hs : survives 288 ⟨1, 0, lo + n⟩ <;> simp [hs] at hterms ⊢
      · exact ih hterms.2 (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead0 : allDead 0 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead10 : allDead 10 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead20 : allDead 20 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead30 : allDead 30 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead40 : allDead 40 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead50 : allDead 50 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead60 : allDead 60 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead70 : allDead 70 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead80 : allDead 80 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem dead90 : allDead 90 10 = true := by decide +kernel

private theorem certified_starts (off : ℕ) (ho : off < 100) :
    survives 288 ⟨1, 0, off⟩ = false := by
  have groups (g : ℕ) (hg : g < 10) : allDead (10 * g) 10 = true := by
    interval_cases g
    · exact dead0
    · exact dead10
    · exact dead20
    · exact dead30
    · exact dead40
    · exact dead50
    · exact dead60
    · exact dead70
    · exact dead80
    · exact dead90
  exact allDead_sound (groups (off / 10) (by omega)) (by omega) (by omega)

theorem terminates : ∀ s : ℕ, 0 < s → ∃ n : ℕ, OMA.S_oeis_a121805.commaSeq s n = none :=
  termination_of_certificate certified_starts

end CommaDecimal

theorem OMA.solution : type_of% @OMA.S_oeis_a121805.main :=
  CommaDecimal.terminates
