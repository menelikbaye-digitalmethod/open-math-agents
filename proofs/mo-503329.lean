import OMAStatements.S_mo_503329

namespace Proof_S_mo_503329

open OMA.S_mo_503329

/- The witness edge lies in a union of two congruence classes, with the
additional condition that each vertex is 1 modulo a large power of two.
The covers rule out leaving that union, and the power-of-two condition keeps
every neighbor larger than the divisors used in the covers. -/

private abbrev Vertex := {p : ℕ // p.Prime}

/-- Binary modular exponentiation with a bound on the number of bits. -/
private def modularPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, r => r % m
  | fuel + 1, a, k, r =>
    modularPower m fuel (a * a % m) (k / 2)
      (if k % 2 = 0 then r else r * a % m)

private lemma modularPower_spec (m fuel a k r : ℕ) (hk : k < 2 ^ fuel) :
    modularPower m fuel a k r = (r * a ^ k) % m := by
  induction fuel generalizing a k r with
  | zero =>
    have h : k = 0 := Nat.lt_one_iff.mp hk
    simp [modularPower, h]
  | succ fuel ih =>
    have hhalf : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    rw [modularPower, ih _ _ _ hhalf]
    have hbase : a * a % m ≡ a * a [MOD m] := Nat.mod_modEq _ _
    have hp := hbase.pow (k / 2)
    have hpow : (a * a) ^ (k / 2) = a ^ (2 * (k / 2)) := by
      rw [← pow_two, ← pow_mul]
    rw [hpow] at hp
    by_cases h : k % 2 = 0
    · rw [if_pos h]
      rw [show 2 * (k / 2) = k by omega] at hp
      exact hp.mul_left r
    · rw [if_neg h]
      have hacc : r * a % m ≡ r * a [MOD m] := Nat.mod_modEq _ _
      have hmul := hacc.mul hp
      rw [mul_assoc, ← pow_succ', show 2 * (k / 2) + 1 = k by omega] at hmul
      exact hmul

private lemma pow_eq_neg_one_of_mod {m w k : ℕ} (hm : 0 < m)
    (h : w ^ k % m = m - 1) : (w : ZMod m) ^ k = -1 := by
  have he : (w : ZMod m) ^ k = ((m - 1 : ℕ) : ZMod m) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    change w ^ k % m = (m - 1) % m
    have hs : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    exact h.trans hs.symm
  rw [he]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    ((m - 1 : ℕ) : ZMod m) + 1 = ((m - 1 + 1 : ℕ) : ZMod m) := by
      simp only [Nat.cast_add, Nat.cast_one]
    _ = 0 := by rw [Nat.sub_add_cancel hm, ZMod.natCast_self]

/-- The two prime witnesses have a common large power of two dividing their predecessors.
The order of a modular power forces every prime divisor to exceed the square root. -/
private lemma prime_of_power_certificate {a e w : ℕ} (ha : 0 < a)
    (ha' : a < 2 ^ (e + 1))
    (hw : (w : ZMod (a * 2 ^ (e + 1) + 1)) ^ (a * 2 ^ e) = -1) :
    (a * 2 ^ (e + 1) + 1).Prime := by
  let n := a * 2 ^ (e + 1) + 1
  let d := n.minFac
  change n.Prime
  have hn : 1 < n := by
    have h := Nat.mul_pos ha (by positivity : 0 < (2 : ℕ) ^ (e + 1))
    dsimp [n]
    omega
  have hd : d ∣ n := Nat.minFac_dvd n
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  let : Fact d.Prime := ⟨hdp⟩
  have hdgt : 2 < d := by
    by_contra! hle
    have he : d = 2 := Nat.le_antisymm hle hdp.two_le
    have hn2 : 2 ∣ n := he ▸ hd
    have heven : 2 ∣ a * 2 ^ (e + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left 2 _
    have hone := Nat.dvd_sub hn2 heven
    have hsub : n - a * 2 ^ (e + 1) = 1 := by dsimp [n]; omega
    rw [hsub] at hone
    norm_num at hone
  let : Fact (2 < d) := ⟨hdgt⟩
  let u : ZMod d := (w : ZMod d) ^ a
  have hu : u ^ (2 ^ e) = -1 := by
    dsimp only [u]
    rw [← pow_mul]
    have h := congrArg (ZMod.castHom hd (ZMod d)) hw
    simpa only [map_pow, map_natCast, map_neg, map_one] using h
  have hu' : u ^ (2 ^ (e + 1)) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hu]
    norm_num
  have hord : orderOf u = 2 ^ (e + 1) := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by positivity) hu' ?_
    intro r hr hrd
    have hr2 : r = 2 := Nat.prime_eq_prime_of_dvd_pow hr Nat.prime_two hrd
    subst r
    rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2), hu]
    exact ZMod.neg_one_ne_one
  have hne : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2 : ℕ) ^ (e + 1) ≠ 0)] at hu'
    exact zero_ne_one hu'
  have hdiv : 2 ^ (e + 1) ∣ d - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have hlt : 2 ^ (e + 1) < d := by
    have := Nat.le_of_dvd (by omega : 0 < d - 1) hdiv
    omega
  have hsmall : n ≤ (2 ^ (e + 1)) ^ 2 := by
    have hpos : 0 < (2 : ℕ) ^ (e + 1) := by positivity
    calc
      n ≤ (a + 1) * 2 ^ (e + 1) := by dsimp [n]; rw [Nat.add_mul, one_mul]; omega
      _ ≤ (2 ^ (e + 1)) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (by omega)
  by_contra hnp
  exact (not_lt_of_ge (Nat.minFac_sq_le_self (by omega) hnp))
    (hsmall.trans_lt (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)))

private lemma prime_of_computed_certificate {a e w fuel : ℕ} (ha : 0 < a)
    (ha' : a < 2 ^ (e + 1)) (hbits : a * 2 ^ e < 2 ^ fuel)
    (hcalc : modularPower (a * 2 ^ (e + 1) + 1) fuel w (a * 2 ^ e) 1 =
      a * 2 ^ (e + 1)) : (a * 2 ^ (e + 1) + 1).Prime := by
  apply prime_of_power_certificate ha ha' (w := w)
  apply pow_eq_neg_one_of_mod (m := a * 2 ^ (e + 1) + 1) (Nat.succ_pos _)
  rw [modularPower_spec _ _ _ _ _ hbits, one_mul] at hcalc
  simpa only [Nat.add_sub_cancel] using hcalc

private def coefficient : ℕ :=
  301172310896533227784990425819161970952517459124760959889676366019638462681021835345975005640278790591779826218452475723441591130603982144273969788533811806642284259793445327466323225376639438129212812537575432412373155

private def first : ℕ := coefficient * 2 ^ 892 + 1
private def second : ℕ := (coefficient + 1) * 2 ^ 892 + 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma first_prime : first.Prime := by
  unfold first
  refine prime_of_computed_certificate (a := coefficient) (e := 891) (w := 11)
    (fuel := 1700) ?_ ?_ ?_ ?_ <;> unfold coefficient <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma second_prime : second.Prime := by
  unfold second
  refine prime_of_computed_certificate (a := coefficient + 1) (e := 891) (w := 3)
    (fuel := 1700) ?_ ?_ ?_ ?_ <;> unfold coefficient <;> decide +kernel

private def firstVertex : Vertex := ⟨first, first_prime⟩
private def secondVertex : Vertex := ⟨second, second_prime⟩

private lemma witness_gap : first + 2 ^ 892 = second := by
  unfold first second
  ring

private abbrev period : ℕ := 720
private abbrev shift : ℕ := 172
private abbrev twoPower : ℕ := 2 ^ shift
private abbrev divisorBound : ℕ := 2 ^ (shift - 1)

private def modulus : ℕ :=
  122570050291155273305082849054020306569069180201891385619939319915915530831649240447303555598751301951861886523363020684814379204248194051546291366687801480313836635915048442733187155924162479501899190949602193158235

private def factors : List ℕ :=
  [3, 7, 5, 31, 17, 73, 11, 13, 151, 257, 19, 41, 241, 331, 37, 109, 61681, 631, 23311, 97, 673,
  61, 1321, 433, 38737, 4278255361, 18837001, 4562284561, 577, 487824887233, 181, 54001,
  29247661, 394783681, 46908728641, 168692292721, 469775495062434961, 8369281,
  750016890283777055704738227247474485366338380663681]

private def factorCheck (r : ℕ) : Bool :=
  decide (2 ≤ r ∧ r < divisorBound) && (modulus % r == 0)

private lemma factor_bounds {r : ℕ} (hr : r ∈ factors) :
    2 ≤ r ∧ r < divisorBound ∧ r ∣ modulus := by
  have hall : factors.all factorCheck = true := by decide
  have h := List.all_eq_true.mp hall r hr
  simp only [factorCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩

private def blocksAbove (a k r : ℕ) : Bool := (a + 2 ^ k) % r == 0
private def blocksBelow (a k r : ℕ) : Bool := a % r == (2 ^ k) % r

/-- The only gaps in the four divisibility covers are the forward edges from
the first class and the backward edges from the second, at exponent 172 modulo 720. -/
private def coverCheck (k : ℕ) : Bool :=
  ((k == shift) || factors.any (blocksAbove first k)) &&
  factors.any (blocksBelow first k) &&
  factors.any (blocksAbove second k) &&
  ((k == shift) || factors.any (blocksBelow second k))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
private lemma cover_verified : (List.range period).all coverCheck = true := by
  decide +kernel

private lemma cover_at {k : ℕ} (hk : k < period) :
    (k = shift ∨ ∃ r ∈ factors, r ∣ first + 2 ^ k) ∧
    (∃ r ∈ factors, first ≡ 2 ^ k [MOD r]) ∧
    (∃ r ∈ factors, r ∣ second + 2 ^ k) ∧
    (k = shift ∨ ∃ r ∈ factors, second ≡ 2 ^ k [MOD r]) := by
  have h := List.all_eq_true.mp cover_verified k (List.mem_range.mpr hk)
  simpa only [coverCheck, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    blocksAbove, blocksBelow, beq_iff_eq, Nat.ModEq, Nat.dvd_iff_mod_eq_zero, and_assoc] using h

set_option maxRecDepth 4096 in
private lemma reduce_exponent (k : ℕ) :
    2 ^ k ≡ 2 ^ (k % period) [MOD modulus] := by
  have hp : 2 ^ period ≡ 1 [MOD modulus] := by
    unfold Nat.ModEq modulus
    decide +kernel
  calc
    2 ^ k = 2 ^ (k % period) * (2 ^ period) ^ (k / period) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (k % period) * 1 ^ (k / period) [MOD modulus] := (hp.pow _).mul_left _
    _ = 2 ^ (k % period) := by simp

private lemma power_zero {k : ℕ} (hk : shift ≤ k) : 2 ^ k ≡ 0 [MOD twoPower] :=
  Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 hk)

private lemma large_of_residue {v : ℕ} (hv : v.Prime) (h : v ≡ 1 [MOD twoPower]) :
    twoPower < v := by
  have hm : 1 < twoPower := by decide
  have he : v % twoPower = 1 := (show v % twoPower = 1 % twoPower from h).trans (Nat.mod_eq_of_lt hm)
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt] at he
    exact hv.ne_one he
  · rw [Nat.mod_self] at he
    omega

private lemma lower_neighbor_large {v q k : ℕ} (hv : v.Prime)
    (hv₂ : v ≡ 1 [MOD twoPower]) (hq : q.Prime) (he : q + 2 ^ k = v) :
    divisorBound < q := by
  have hm : twoPower = 2 * divisorBound := by decide
  by_cases hk : shift ≤ k
  · have heq : q + 2 ^ k ≡ 1 + 0 [MOD twoPower] := by
      simpa only [he, add_zero] using hv₂
    have hq₂ := Nat.ModEq.add_right_cancel (power_zero hk) heq
    have := large_of_residue hq hq₂
    omega
  · have hp : 2 ^ k ≤ divisorBound := Nat.pow_le_pow_right (by decide) (by omega)
    have := large_of_residue hv hv₂
    omega

private lemma blocks_up {a v q k r : ℕ} (hv₂ : v ≡ 1 [MOD twoPower])
    (hv : v.Prime) (hq : q.Prime) (hc : v ≡ a [MOD modulus]) (he : v + 2 ^ k = q)
    (hr : r ∈ factors) (hrd : r ∣ a + 2 ^ (k % period)) : False := by
  obtain ⟨hr₂, hrB, hrM⟩ := factor_bounds hr
  have hx := (Nat.ModEq.of_dvd hrM hc).add (Nat.ModEq.of_dvd hrM (reduce_exponent k))
  have hqr : r ∣ q := by
    rw [← he]
    exact (hx.dvd_iff dvd_rfl).mpr hrd
  have heq := (Nat.dvd_prime_two_le hq hr₂).mp hqr
  have hB : divisorBound ≤ twoPower := by decide
  have hle : v ≤ q := by
    rw [← he]
    exact Nat.le_add_right _ _
  have hqr' : q < twoPower := heq ▸ hrB.trans_le hB
  exact (not_lt_of_ge ((large_of_residue hv hv₂).le.trans hle)) hqr'

private lemma blocks_down {a v q k r : ℕ} (hv₂ : v ≡ 1 [MOD twoPower])
    (hv : v.Prime) (hq : q.Prime) (hc : v ≡ a [MOD modulus]) (he : q + 2 ^ k = v)
    (hr : r ∈ factors) (hrd : a ≡ 2 ^ (k % period) [MOD r]) : False := by
  obtain ⟨hr₂, hrB, hrM⟩ := factor_bounds hr
  have hvd := ((Nat.ModEq.of_dvd hrM hc).trans hrd).trans
    (Nat.ModEq.of_dvd hrM (reduce_exponent k)).symm
  have hx : q + 2 ^ k ≡ 0 + 2 ^ k [MOD r] := by
    simpa only [he, zero_add] using hvd
  have hqr := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hx)
  have heq := (Nat.dvd_prime_two_le hq hr₂).mp hqr
  have := lower_neighbor_large hv hv₂ hq he
  omega

private def separated (v : Vertex) : Prop :=
  v.1 ≡ 1 [MOD twoPower] ∧
    (v.1 ≡ first [MOD modulus] ∨ v.1 ≡ second [MOD modulus])

private lemma allowed_shift {k : ℕ} (hk : k % period = shift) :
    (2 ^ k ≡ 2 ^ 892 [MOD modulus]) ∧ (2 ^ k ≡ 0 [MOD twoPower]) := by
  have h892 : 892 % period = shift := by decide
  refine ⟨(reduce_exponent k).trans ?_, power_zero ?_⟩
  · rw [hk, ← h892]
    exact (reduce_exponent 892).symm
  · rw [← hk]
    exact Nat.mod_le _ _

private lemma separated_closed {v q : Vertex} (hv : separated v) (h : Γ.Adj v q) :
    separated q := by
  obtain ⟨hv₂, hv | hv⟩ := hv <;>
    rcases h.2 with ⟨k, hk⟩ | ⟨k, hk⟩
  all_goals have C := cover_at (Nat.mod_lt k (by decide : 0 < period))
  · rcases C.1 with h | ⟨r, hr, hrd⟩
    · obtain ⟨hm, h₂⟩ := allowed_shift h
      exact ⟨by simpa only [hk, add_zero] using hv₂.add h₂,
        Or.inr (by simpa only [hk, witness_gap] using hv.add hm)⟩
    · exact (blocks_up hv₂ v.2 q.2 hv hk hr hrd).elim
  · obtain ⟨r, hr, hrd⟩ := C.2.1
    exact (blocks_down hv₂ v.2 q.2 hv hk hr hrd).elim
  · obtain ⟨r, hr, hrd⟩ := C.2.2.1
    exact (blocks_up hv₂ v.2 q.2 hv hk hr hrd).elim
  · rcases C.2.2.2 with h | ⟨r, hr, hrd⟩
    · obtain ⟨hm, h₂⟩ := allowed_shift h
      have hsmall : q.1 + 2 ^ k ≡ 1 + 0 [MOD twoPower] := by
        simpa only [hk, add_zero] using hv₂
      have hlarge : q.1 + 2 ^ k ≡ first + 2 ^ 892 [MOD modulus] := by
        simpa only [hk, witness_gap] using hv
      exact ⟨Nat.ModEq.add_right_cancel h₂ hsmall,
        Or.inl (Nat.ModEq.add_right_cancel hm hlarge)⟩
    · exact (blocks_down hv₂ v.2 q.2 hv hk hr hrd).elim

private def twoVertex : Vertex := ⟨2, Nat.prime_two⟩
private def threeVertex : Vertex := ⟨3, Nat.prime_three⟩

private lemma first_has_edge : Γ.Adj firstVertex secondVertex := by
  change firstVertex ≠ secondVertex ∧
    ((∃ k : ℕ, first + 2 ^ k = second) ∨ ∃ k : ℕ, second + 2 ^ k = first)
  refine ⟨?_, Or.inl ⟨892, witness_gap⟩⟩
  intro h
  have he := congrArg Subtype.val h
  change first = second at he
  have hlt : first < first + 2 ^ 892 := Nat.lt_add_of_pos_right (by positivity)
  rw [witness_gap] at hlt
  exact (ne_of_lt hlt) he

private lemma two_has_edge : Γ.Adj twoVertex threeVertex := by
  refine ⟨?_, Or.inl ⟨0, rfl⟩⟩
  intro h
  exact (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val h)

private lemma first_in_separated : separated firstVertex := by
  refine ⟨?_, Or.inl Nat.ModEq.rfl⟩
  have hp : 2 ^ 892 ≡ 0 [MOD twoPower] := power_zero (by decide)
  change first ≡ 1 [MOD twoPower]
  simpa only [first, mul_zero, zero_add] using (hp.mul_left coefficient).add Nat.ModEq.rfl

private lemma two_outside_separated : ¬ separated twoVertex := by
  exact fun h => (by decide : ¬ (2 ≡ 1 [MOD twoPower])) h.1

private lemma reachable_stays_separated {v q : Vertex} (hv : separated v)
    (h : Γ.Reachable v q) : separated q := by
  have H := (SimpleGraph.reachable_iff_reflTransGen v q).mp h
  clear h
  induction H with
  | refl => exact hv
  | tail _ step ih => exact separated_closed ih step

private lemma no_common_component :
    ¬ ∃ p : Vertex, ∀ q, Γ.Reachable p q ∨ Isolated q := by
  rintro ⟨p, h⟩
  have hf : Γ.Reachable p firstVertex :=
    (h firstVertex).resolve_right (fun h => h secondVertex first_has_edge)
  have ht : Γ.Reachable p twoVertex :=
    (h twoVertex).resolve_right (fun h => h threeVertex two_has_edge)
  exact two_outside_separated (reachable_stays_separated first_in_separated (hf.symm.trans ht))

end Proof_S_mo_503329

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503329.main) := by
  rintro ⟨⟨p, _, h, _⟩, _⟩
  exact Proof_S_mo_503329.no_common_component ⟨p, h⟩
