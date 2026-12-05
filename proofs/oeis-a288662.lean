import OMAStatements.S_oeis_a288662

/-! Colin Barker's generating function and recurrence for OEIS A288662 (Rule 493, diagonal from the origin to
the corner, read in base 10). The automaton part (the sector invariant and `diagonal`) is copied from the
merged proofs/oeis-a288664.lean (same rule and cells, read in base 2); the base-10 sums are new:
9 a(2m) = 10^(2m+1) - 10^(m+1) for m >= 1 and 9 a(2m+1) = 10^(m+1) - 1. -/


-- The Rule 493 sector and diagonal lemmas are adapted from Garry Taulu’s upstream
-- proof of A288663 (fcebd2a3e). The two sequences read the diagonal in opposite orders.

namespace OMA.A288662

private def tag (k d s : Int) : Option Bool :=
  if s < 0 then some (decide (s % 2 = 1))
  else if d = 0 then some (decide (s % 2 = 0 ∧ (0 < s ∨ k = 0)))
  else if d = 1 then some true
  else if d = 2 then some (if k % 2 = 1 ∧ 0 < s then decide (s % 2 = 0) else decide (s % 2 = 1))
  else if d = 3 then some (decide (k % 2 = 1 ∨ 0 < s))
  else none

private def fits (o : Option Bool) (b : Bool) : Prop := o = none ∨ o = some b

private instance decFits (o : Option Bool) (b : Bool) : Decidable (fits o b) := by
  unfold fits
  infer_instance

private def upd (c e w n s : Bool) : Bool :=
  (493 : Nat).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private def east (k d s : Int) :=
  if d = 0 then tag k 1 (s-2) else tag (k+1) (d-1) s
private def west (k d s : Int) :=
  if k = 0 then east k d s else tag (k-1) (d+1) s
private def south (k d s : Int) :=
  if d = 0 then west k d s else tag k (d-1) (s+2)

private def legal (k d s : Int) : Prop := ∀ c e w n a : Bool,
  fits (tag k d s) c → fits (east k d s) e → fits (west k d s) w →
  fits (tag k (d+1) (s-2)) n → fits (south k d s) a → fits (tag k d (s+1)) (upd c e w n a)

private def allBool (P : Bool → Prop) (inst : ∀ b, Decidable (P b)) : Decidable (∀ v, P v) := by
  letI : Decidable (P false) := inst false
  letI : Decidable (P true) := inst true
  exact decidable_of_iff (P false ∧ P true) (by
    constructor
    · intro h v; cases v
      · exact h.1
      · exact h.2
    · intro h; exact ⟨h false, h true⟩)

private instance decLegal (k d s : Int) : Decidable (legal k d s) := by
  unfold legal
  apply @allBool
  intro c
  apply @allBool
  intro e
  apply @allBool
  intro w
  apply @allBool
  intro n
  apply @allBool
  intro a
  infer_instance

private def kc (k : Int) := if k < 2 then k else 2 + k % 2
private def dc (d : Int) := min d 5
private def sc (s : Int) := if 5 < s then 4 + s % 2 else if s < -5 then -4 - s % 2 else s

private theorem sameTag (k d s i j w : Int) (hi : -1 ≤ i ∧ i ≤ 1)
    (hj : -1 ≤ j ∧ j ≤ 1) (hw : -2 ≤ w ∧ w ≤ 2) :
    tag (k+i) (d+j) (s+w) = tag (kc k+i) (dc d+j) (sc s+w) := by
  have hk0 : (k+i = 0) = (kc k+i = 0) := by unfold kc; split <;> apply propext <;> omega
  have hkp : (k+i)%2 = (kc k+i)%2 := by unfold kc; split <;> omega
  have hd (v : Int) (hv : 0 ≤ v ∧ v ≤ 3) : (d+j=v) = (dc d+j=v) := by
    unfold dc; rw [Int.min_def]; split <;> apply propext <;> omega
  have hsp : (s+w)%2 = (sc s+w)%2 := by unfold sc; split <;> (try split) <;> omega
  have hsneg : (s+w<0) = (sc s+w<0) := by unfold sc; split <;> (try split) <;> apply propext <;> omega
  have hspos : (0<s+w) = (0<sc s+w) := by unfold sc; split <;> (try split) <;> apply propext <;> omega
  unfold tag
  simp only [hk0,hkp,hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hsp,hsneg,hspos]

private theorem localCheck : ∀ k : Fin 4, ∀ d : Fin 6, ∀ a : Fin 11,
  ¬ (k.val = 0 ∧ d.val = 0 ∧ a.val = 4) →
  legal (k.val : Int) (d.val : Int) ((a.val : Int) - 5) := by
  decide +kernel

private theorem localAll (k d s : Int) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (ht : 0 ≤ 2*(k+d)+s) : legal k d s := by
  have k0 : (k=0) = (kc k=0) := by unfold kc; split <;> apply propext <;> omega
  have d0 : (d=0) = (dc d=0) := by unfold dc; rw [Int.min_def]; split <;> apply propext <;> omega
  have t0 := sameTag k d s 0 0 0 (by decide) (by decide) (by decide)
  have ta := sameTag k d s 0 0 1 (by decide) (by decide) (by decide)
  have tn := sameTag k d s 0 1 (-2) (by decide) (by decide) (by decide)
  have te := sameTag k d s 1 (-1) 0 (by decide) (by decide) (by decide)
  have tw := sameTag k d s (-1) 1 0 (by decide) (by decide) (by decide)
  have ts := sameTag k d s 0 (-1) 2 (by decide) (by decide) (by decide)
  simp only [Int.add_zero, Int.add_neg_one] at t0 ta tn te tw ts
  have tminus (b : Int) : b + (-2) = b-2 := by omega
  simp only [tminus] at tn
  have de : east k d s = east (kc k) (dc d) (sc s) := by
    unfold east
    by_cases z : d = 0
    · have zz := Eq.mp d0 z
      simp only [if_pos z, if_pos zz]
      simpa only [z, show dc 0 = 0 by decide, Int.zero_add] using tn
    · have zz : dc d ≠ 0 := fun h => z (Eq.mpr d0 h)
      simp only [if_neg z, if_neg zz, te]
  have dw : west k d s = west (kc k) (dc d) (sc s) := by
    unfold west
    simp only [k0,de,tw]
  have ds : south k d s = south (kc k) (dc d) (sc s) := by
    unfold south
    simp only [d0,dw,ts]
  unfold legal
  rw [t0,ta,de,dw,ds,tn]
  have kb : 0 ≤ kc k ∧ kc k < 4 := by unfold kc; split <;> omega
  have db : 0 ≤ dc d ∧ dc d < 6 := by unfold dc; rw [Int.min_def]; split <;> omega
  have sb : 0 ≤ sc s+5 ∧ sc s+5 < 11 := by unfold sc; split <;> (try split) <;> omega
  let K : Fin 4 := ⟨(kc k).toNat, by omega⟩
  let D : Fin 6 := ⟨(dc d).toNat, by omega⟩
  let A : Fin 11 := ⟨(sc s+5).toNat, by omega⟩
  have check := localCheck K D A (by
    dsimp [K,D,A]; intro h
    have : k=0 := by rw [k0]; omega
    have : d=0 := by rw [d0]; omega
    unfold sc at h; split at h <;> (try split at h) <;> omega)
  dsimp [K,D,A] at check
  have cK : (((kc k).toNat : Nat) : Int) = kc k := by omega
  have cD : (((dc d).toNat : Nat) : Int) = dc d := by omega
  have cA : (((sc s+5).toNat : Nat) : Int) - 5 = sc s := by omega
  rw [cK,cD,cA] at check
  exact check


open OMA.S_oeis_a288662

private theorem flipCell (t : Nat) (x y : Int) : cell 493 t (-x) y = cell 493 t x y := by
  induction t generalizing x y with
  | zero =>
    simp only [cell]
    congr 1
    apply propext
    omega
  | succ t ih =>
    simp only [cell, show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega, ih]
    congr 1 <;> omega

private theorem swapCell (t : Nat) (x y : Int) : cell 493 t y x = cell 493 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    have a := ih x y
    have b := ih x (y+1)
    have c := ih x (y-1)
    have d := ih (x+1) y
    have e := ih (x-1) y
    simp only [cell]
    rw [a,b,c,d,e]
    congr 1 <;> omega

private theorem sector (t : Nat) (k d : Int) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    fits (tag k d ((t:Int)-2*(k+d))) (cell 493 t k (k+d)) := by
  induction t generalizing k d with
  | zero =>
    by_cases z : k+d=0
    · have k0 : k=0 := by omega
      have d0 : d=0 := by omega
      subst k; subst d
      decide
    · have neg : (0:Int)-2*(k+d)<0 := by omega
      change fits (tag k d ((0:Int)-2*(k+d))) (cell 493 0 k (k+d))
      unfold fits tag
      rw [if_pos neg]
      simp [cell,z]
  | succ t ih =>
    let s : Int := (t:Int)-2*(k+d)
    let X : Int → Int → Bool := cell 493 t
    have c : fits (tag k d s) (X k (k+d)) := ih k d hk hd
    have e : fits (east k d s) (X (k+1) (k+d)) := by
      unfold east
      by_cases dz : d=0
      · subst d
        have he := ih k 1 hk (by decide)
        change fits (tag k 1 (s-2)) (cell 493 t (k+1) (k+0))
        rw [Int.add_zero, swapCell t k (k+1)]
        rwa [show s-2 = (t:Int)-2*(k+1) by dsimp [s]; omega]
      · rw [if_neg dz]
        have he := ih (k+1) (d-1) (by omega) (by omega)
        rwa [show (k+1)+(d-1) = k+d by omega] at he
    have w : fits (west k d s) (X (k-1) (k+d)) := by
      unfold west
      by_cases kz : k=0
      · rw [if_pos kz]
        subst k
        have r := flipCell t 1 ((0:Int)+d)
        change fits (east 0 d s) (cell 493 t (0-1) (0+d))
        exact r.symm ▸ e
      · rw [if_neg kz]
        have hw := ih (k-1) (d+1) (by omega) (by omega)
        rwa [show (k-1)+(d+1) = k+d by omega] at hw
    have n : fits (tag k (d+1) (s-2)) (X k ((k+d)+1)) := by
      have hn := ih k (d+1) hk (by omega)
      rw [show k+(d+1)=(k+d)+1 by omega, show (t:Int)-2*((k+d)+1)=s-2 by dsimp [s]; omega] at hn
      exact hn
    have a : fits (south k d s) (X k ((k+d)-1)) := by
      unfold south
      by_cases dz : d=0
      · rw [if_pos dz]
        subst d
        simp only [Int.add_zero] at w ⊢
        change fits (west k 0 s) (cell 493 t k (k-1))
        rw [swapCell t (k-1) k]
        exact w
      · rw [if_neg dz]
        have ha := ih k (d-1) hk (by omega)
        rw [show k+(d-1)=(k+d)-1 by omega, show (t:Int)-2*((k+d)-1)=s+2 by dsimp [s]; omega] at ha
        exact ha
    have h := localAll k d s hk hd (by dsimp [s]; omega) _ _ _ _ _ c e w n a
    change fits (tag k d (((t+1:Nat):Int)-2*(k+d))) (upd _ _ _ _ _)
    rw [show (((t+1:Nat):Int)-2*(k+d))=s+1 by dsimp [s]; omega]
    exact h

theorem diagonal (t j : Nat) : OMA.S_oeis_a288662.cell 493 t (j : Int) (j : Int) = true ↔
    ((t < 2*j ∧ t % 2 = 1) ∨ (2*j ≤ t ∧ t % 2 = 0 ∧ (2*j < t ∨ j = 0))) := by
  have h := sector t (j:Int) 0 (by omega) (by omega)
  simp only [Int.add_zero] at h
  unfold fits tag at h
  by_cases ht : (t:Int)-2*(j:Int)<0
  · simp only [if_pos ht, Option.some.injEq, Option.some_ne_none, false_or] at h
    rw [←h]
    simp only [decide_eq_true_eq]
    omega
  · simp only [if_neg ht, if_true, Option.some.injEq, Option.some_ne_none, false_or] at h
    rw [←h]
    simp only [decide_eq_true_eq]
    omega

end OMA.A288662

open OMA.S_oeis_a288662

namespace OMA.A288662

lemma reversed (t : ℕ) : a t = ∑ i ∈ Finset.range (t+1),
    if cell 493 t ((t-i : ℕ) : ℤ) ((t-i : ℕ) : ℤ) then (10 : ℤ)^i else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect (fun i : ℕ =>
    if cell 493 t (i : ℤ) (i : ℤ) then (10 : ℤ)^(t-i) else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel]
  rw [show t - (t-i) = i by omega]

lemma ten_sum (n : ℕ) : 9 * (∑ i ∈ Finset.range n, (10 : ℤ) ^ i) = 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

lemma prefix_sum (N m : ℕ) (h : m ≤ N) :
    9 * (∑ i ∈ Finset.range N, if i < m then (10 : ℤ) ^ i else 0) = 10 ^ m - 1 := by
  have hf : (Finset.range N).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hf, ten_sum]

lemma suffix_sum (N m : ℕ) (h : m ≤ N) :
    9 * (∑ i ∈ Finset.range N, if m ≤ i then (10 : ℤ) ^ i else 0) = 10 ^ N - 10 ^ m := by
  have splitSum : ∀ i : ℕ, (if m ≤ i then (10 : ℤ) ^ i else 0) =
      10 ^ i - (if i < m then 10 ^ i else 0) := by
    intro i
    by_cases hi : i < m
    · simp [hi, Nat.not_le_of_lt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  simp only [splitSum, Finset.sum_sub_distrib, mul_sub, ten_sum, prefix_sum N m h]
  ring

lemma even_closed (m : ℕ) (hm : 1 ≤ m) : 9 * a (2*m) = 10^(2*m+1) - 10^(m+1) := by
  rw [reversed]
  have hh (i : ℕ) : cell 493 (2*m) ((2*m-i : ℕ) : ℤ) ((2*m-i : ℕ) : ℤ) = true ↔ m+1 ≤ i :=
    (diagonal _ _).trans (by omega)
  simp only [hh]
  exact suffix_sum _ _ (by omega)

lemma odd_closed (m : ℕ) : 9 * a (2*m+1) = 10^(m+1) - 1 := by
  rw [reversed]
  have hh (i : ℕ) : cell 493 (2*m+1) ((2*m+1-i : ℕ) : ℤ) ((2*m+1-i : ℕ) : ℤ) = true ↔ i < m+1 :=
    (diagonal _ _).trans (by omega)
  simp only [hh]
  exact prefix_sum _ _ (by omega)

lemma ev (m : ℕ) (hm : 1 ≤ m) : (a (2*m) : ℚ) = (10^(2*m+1) - 10^(m+1)) / 9 := by
  have h : ((9 * a (2*m) : ℤ) : ℚ) = ((10^(2*m+1) - 10^(m+1) : ℤ) : ℚ) := by rw [even_closed m hm]
  push_cast at h
  linarith

lemma od (m : ℕ) (_hm : 0 ≤ m) : (a (2*m+1) : ℚ) = (10^(m+1) - 1) / 9 := by
  have h : ((9 * a (2*m+1) : ℤ) : ℚ) = ((10^(m+1) - 1 : ℤ) : ℚ) := by rw [odd_closed m]
  push_cast at h
  linarith

open PowerSeries

private lemma recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℚ) = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 4 := ⟨m - 4, by omega⟩
    rw [show 2 * (p + 4) - 2 = 2 * (p + 3) by omega, show 2 * (p + 4) - 4 = 2 * (p + 2) by omega, show 2 * (p + 4) - 6 = 2 * (p + 1) by omega]
    rw [ev (p + 4) (by omega), ev (p + 3) (by omega), ev (p + 2) (by omega), ev (p + 1) (by omega)]
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    rw [show 2 * (p + 3) + 1 - 2 = 2 * (p + 2) + 1 by omega, show 2 * (p + 3) + 1 - 4 = 2 * (p + 1) + 1 by omega, show 2 * (p + 3) + 1 - 6 = 2 * (p + 0) + 1 by omega]
    rw [od (p + 3) (by omega), od (p + 2) (by omega), od (p + 1) (by omega), od (p + 0) (by omega)]
    ring

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by decide)
private lemma v1 : (a 1 : ℚ) = 1 := by have h := od 0 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v2 : (a 2 : ℚ) = 100 := by have h := ev 1 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v3 : (a 3 : ℚ) = 11 := by have h := od 1 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v4 : (a 4 : ℚ) = 11000 := by have h := ev 2 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v5 : (a 5 : ℚ) = 111 := by have h := od 2 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v6 : (a 6 : ℚ) = 1110000 := by have h := ev 3 (by norm_num); norm_num at h; exact_mod_cast h

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 7) : ℚ) + (-111 : ℚ) * (a (m + 5) : ℚ) + (1110 : ℚ) * (a (m + 3) : ℚ) + (-1000 : ℚ) * (a (m + 1) : ℚ) = 0 := by
  have h := recurrence (m + 7) (by omega)
  rw [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega] at h
  linarith

private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℚ) = 1 + X - 11 * X ^ 2 - 100 * X ^ 3 + 1010 * X ^ 4 - 1000 * X ^ 6 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-111 : ℚ) * (S * X ^ 2) + PowerSeries.C (1110 : ℚ) * (S * X ^ 4) + PowerSeries.C (-1000 : ℚ) * (S * X ^ 6) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + X - 11 * X ^ 2 - 100 * X ^ 3 + 1010 * X ^ 4 - 1000 * X ^ 6 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (-11 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (-100 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (1010 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (-1000 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA.A288662

theorem OMA.solution : type_of% @OMA.S_oeis_a288662.main :=
  ⟨OMA.A288662.generating_function, OMA.A288662.recurrence⟩
