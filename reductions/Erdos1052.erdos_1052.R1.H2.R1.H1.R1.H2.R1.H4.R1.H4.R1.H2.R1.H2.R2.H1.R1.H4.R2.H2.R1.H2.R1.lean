import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1

/-!
# Five forced divisors and two remaining cases in Erdős 1052

Credit: @ryouiki.

In the branch with one repeated odd prime 53 and without 3391, the eight
specified divisors together with 3 and 5 form the starting set. For binary
valuation at least 64 the finite search forces five more divisors, then
forces 3472771 or 4194271. The first supplies a factor 16381 through its
successor; the second supplies 131071. Each factor has only one simple
prime supplier. The remaining questions ask for a uniform valuation bound
in the two disjoint cases.

In the first case every further simple prime is at least 17841910. In
the second case it is at least 9471326. These bounds follow by inserting
one additional factor into the product of unitary abundancies for the
sixteen specified simple primes, which must stay below two.

The search uses the imported finite-search and tail bounds of @aroth01
and @Kay0k1, and the checkpoint method used by @ChristFollower873461.
All numerical certificates are checked by the kernel.
-/

namespace OMA.GateMin

lemma abundance_lower {A D p lo : ℕ} (good : (p+1) * A < 2 * (p * D))
    (h : 2 * (lo - 1) * D ≤ lo * A) : lo ≤ p := by
  by_contra! hsmall
  have hlo : lo - 1 + 1 = lo := by omega
  have hpD : A ≤ 2*D := by
    by_contra! h'
    nlinarith [Nat.mul_le_mul_left p h'.le]
  have hd : 2*D-A+A = 2*D := Nat.sub_add_cancel hpD
  have hm := Nat.mul_le_mul_right (2*D-A) (show p ≤ lo-1 by omega)
  nlinarith [congrArg (fun t : ℕ => p*t) hd, congrArg (fun t : ℕ => (lo-1)*t) hd,
    congrArg (fun t : ℕ => t*A) hlo]

set_option maxHeartbeats 1200000 in
/-- A least-prime certificate supplies a smaller case with one more prime. -/
theorem step {P : Finset ℕ} {m K K' : ℕ} (C : Nat.Prime 53 ∧ 5 ≤ 53 ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      0 < K ∧ K ≤ K' ∧ (K' : ℚ) / K ≤ (((53 : ℕ) : ℚ) ^ 32 + 1) / ((53 : ℕ) : ℚ) ^ 32 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 53 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 53 → ∀ p ∈ P, ∀ r ∈ P, c ∣ p + 1 → c ∣ r + 1 → p = r) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 53 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ 64 ≤ m) :
  let St := fun (X : List ℕ) (prev : ℕ) => (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ ∀ q ∈ P, q < prev → q ∈ X
  ∀ {prev : ℕ} {X Y : List ℕ}, St X prev → (∀ p ∈ Y, p ∉ P) →
  ∀ (lo steps : ℕ) (choices factors : List ℕ),
  (lo ≤ prev ∨ 2 * (lo - 1) * X.prod ≤ lo * (
      let succProd (L : List ℕ) := (L.map (fun x => x + 1)).prod
      succProd X)) →
(
    let opened (L : List ℕ) := L.filter (fun c => c != 5 && L.all (fun x => (x + 1) % c != 0))
    let succProd (L : List ℕ) := (L.map (fun x => x + 1)).prod
    let jOf (z N : ℕ) := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
    let lowA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) :=
      Nat.ble 5 N && Nat.blt
        ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
    let low (z : ℕ) (L : List ℕ) (N : ℕ) := lowA z (opened L) (succProd L) L.prod N
    let endpoint (lo k : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun start => start) (fun _ ih start => ih (2*start-1)) k lo
    low 53 X (endpoint lo steps) = true) →
(
    let opened (L : List ℕ) := L.filter (fun c => c != 5 && L.all (fun x => (x + 1) % c != 0))
    let subProds (N : ℕ) (l : List ℕ) := List.rec (motive := fun _ => List ℕ) [1]
      (fun c _ ih => ih ++ (ih.map (fun d => c*d)).filter (fun d => decide (d ≤ N))) l
    let candidates (z : ℕ) (O : List ℕ) (N : ℕ) :=
      (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
        (subProds (N / z ^ j) O).map (fun d =>
          2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
    let windows (lo k : ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ)
      (fun _ => []) (fun _ ih start => start :: ih (2*start-1)) k lo
    let certificate (X Y : List ℕ) (lo steps : ℕ) (choices factors : List ℕ) : Bool :=
      (windows lo steps).all fun N => (candidates 53 (opened X) N).all fun v =>
        X.contains v || Y.contains v || choices.contains v ||
        factors.any (fun d => decide (1 < d ∧ d < v ∧ v % d = 0))
    certificate X Y lo steps choices factors = true) → ∃ p ∈ choices, St (p :: X) (p+1) := by
  let St := fun (X : List ℕ) (prev : ℕ) => (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ ∀ q ∈ P, q < prev → q ∈ X
  change ∀ {prev : ℕ} {X Y : List ℕ}, St X prev → _
  intro prev X Y hs blocked lo steps choices factors hgap htail cert
  let opened (L : List ℕ) := L.filter (fun c => c != 5 && L.all (fun x => (x + 1) % c != 0))
  let succProd (L : List ℕ) := (L.map (fun x => x + 1)).prod
  let jOf (z N : ℕ) := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) :=
    Nat.ble 5 N && Nat.blt
      ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let low (z : ℕ) (L : List ℕ) (N : ℕ) := lowA z (opened L) (succProd L) L.prod N
  let up (L : List ℕ) := Nat.ble (2 * L.prod) (succProd L)
  let subProds (N : ℕ) (l : List ℕ) := List.rec (motive := fun _ => List ℕ) [1]
    (fun c _ ih => ih ++ (ih.map (fun d => c*d)).filter (fun d => decide (d ≤ N))) l
  let powMod (v k : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v)
    (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k
  let composite (v : ℕ) :=
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2^64) && (powMod v 8 2 (v-1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v-1) != 1 % v)))
  let candidates (z : ℕ) (O : List ℕ) (N : ℕ) :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProds (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let seen (v : ℕ) (l : List ℕ) := List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l
  let dead (L Y : List ℕ) (v : ℕ) := v == 0 || composite v || seen v L || seen v Y
  let windows (lo k : ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ)
    (fun _ => []) (fun _ ih start => start :: ih (2*start-1)) k lo
  let endpoint (lo k : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun start => start) (fun _ ih start => ih (2*start-1)) k lo
  let certificate (X Y : List ℕ) (lo steps : ℕ) (choices factors : List ℕ) : Bool :=
    (windows lo steps).all fun N => (candidates 53 (opened X) N).all fun v =>
      X.contains v || Y.contains v || choices.contains v ||
      factors.any (fun d => decide (1 < d ∧ d < v ∧ v % d = 0))
  change lo ≤ prev ∨ 2 * (lo - 1) * X.prod ≤ lo * succProd X at hgap
  change low 53 X (endpoint lo steps) = true at htail
  change certificate X Y lo steps choices factors = true at cert
  have window_cover : ∀ {lo k p : ℕ}, lo ≤ p → p < endpoint lo k →
      ∃ N ∈ windows lo k, N ≤ p ∧ p+1 < 2*N := by
    intro lo k p left right
    induction k generalizing lo with
    | zero => simp [endpoint] at right; omega
    | succ k ih =>
      by_cases test : p+1 < 2*lo
      · exact ⟨lo, by simp [windows], left, test⟩
      · obtain ⟨N, hn, hp⟩ := ih (lo := 2*lo-1) (by omega) right
        exact ⟨N, List.mem_cons_of_mem lo hn, hp⟩
  obtain ⟨hcore, hn, prior⟩ := hs
  have hy : ∀ y ∈ ([] : List ℕ), y ∉ P := by simp
  have outside : ∃ p ∈ P, p ∉ X ∧ p < endpoint lo steps := by
    by_contra! H
    exact OMA.Z53S.low_kill
      (opens := ⟨opened, fun _ => rfl⟩) (succProd := ⟨succProd, fun _ => rfl⟩)
      (jOf := ⟨jOf, fun _ _ => rfl⟩) (lowOkA := ⟨lowA, fun _ _ _ _ _ => rfl⟩)
      (lowOk := ⟨low, fun _ _ _ => rfl⟩) C (X := X) (Y := []) (N := endpoint lo steps)
      ⟨hcore, hn, hy, fun p hp hlt => by
        by_contra hnot
        exact (Nat.not_le_of_lt hlt) (H p hp hnot)⟩ htail
  obtain ⟨r, hr, hrX, hrB⟩ := outside
  let outsideSet := P.filter (fun q => q ∉ X)
  have hrMem : r ∈ outsideSet := Finset.mem_filter.mpr ⟨hr, hrX⟩
  let p := outsideSet.min' ⟨r, hrMem⟩
  obtain ⟨hp, hpX⟩ := Finset.mem_filter.mp (outsideSet.min'_mem ⟨r,hrMem⟩)
  have hmin : ∀ q ∈ P, q ∉ X → p ≤ q := fun q hq hqX =>
    outsideSet.min'_le _ (Finset.mem_filter.mpr ⟨hq, hqX⟩)
  have hpre : prev ≤ p := Nat.le_of_not_gt (fun hlt => hpX (prior p hp hlt))
  have hup : up (p :: X) = false := by
    by_contra! H
    apply OMA.Z53S.up_kill
      (upOkA := ⟨fun a b => Nat.ble (2*a) b, fun _ _ => rfl⟩)
      (succProd := ⟨succProd, fun _ => rfl⟩) (upOk := ⟨up, fun _ => rfl⟩)
      C (X := p :: X) (Y := []) (N := prev)
      (OMA.Z53S.incl ⟨hcore, hn, hy, prior⟩ hp hpX) (by simpa only [Bool.not_eq_false] using H)
  have active : (p+1) * succProd X < 2 * (p * X.prod) := by
    apply lt_of_not_ge
    intro h
    have bad : up (p :: X) = true := Nat.ble_eq.mpr h
    simp [hup] at bad
  have hpLo : lo ≤ p := hgap.elim (fun h => h.trans hpre) (abundance_lower active)
  obtain ⟨N, hN, hL, hR⟩ := window_cover hpLo ((hmin r hr hrX).trans_lt hrB)
  have covered : ∀ q ∈ P, q < N → q ∈ X := by
    intro q hq hlt
    by_contra hqX
    exact (Nat.not_le_of_lt (hlt.trans_le hL)) (hmin q hq hqX)
  obtain ⟨hpc, _⟩ := OMA.Z53S.cand_mem
    (subProdsLe := ⟨subProds, fun _ => rfl, fun _ _ _ => rfl⟩)
    (powMod := ⟨powMod, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩) (comp := ⟨composite, fun _ => rfl⟩)
    (opens := ⟨opened, fun _ => rfl⟩) (candsA := ⟨candidates, fun _ _ _ => rfl⟩)
    (cands := ⟨fun z L n => candidates z (opened L) n, fun _ _ _ => rfl⟩)
    (memB := ⟨seen, fun _ => rfl, fun _ _ _ => rfl⟩) (dead := ⟨dead, fun _ _ _ => rfl⟩)
    C (X := X) (Y := []) (N := N) ⟨hcore, hn, hy, covered⟩ hp (Nat.not_lt.mpr hL) hR hpX
  have result := List.all_eq_true.mp (List.all_eq_true.mp cert N hN) p hpc
  have hpY : p ∉ Y := fun h => blocked p h hp
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq] at result
  have chosen : p ∈ choices := by
    rcases result with ((h | h) | h) | ⟨d, _, hd, hlt, hmod⟩
    · exact False.elim (hpX h)
    · exact False.elim (hpY h)
    · exact h
    · have := (Nat.dvd_prime (C.2.2.1 p hp).1).mp (Nat.dvd_of_mod_eq_zero hmod)
      omega
  refine ⟨p, chosen, List.forall_mem_cons.mpr ⟨hp, hcore⟩, List.nodup_cons.mpr ⟨hpX, hn⟩, ?_⟩
  intro q hq hqB
  by_cases hqX : q ∈ X
  · exact List.mem_cons_of_mem p hqX
  · have h := hmin q hq hqX
    exact List.mem_cons.mpr (Or.inl (by omega))

end OMA.GateMin

namespace OMA.GateMin

section

variable {P : Finset ℕ} {St : List ℕ → ℕ → Prop}
  (G : ∀ {prev : ℕ} {X Y : List ℕ}, St X prev → (∀ p ∈ Y, p ∉ P) →
  ∀ (lo steps : ℕ) (choices factors : List ℕ),
  (lo ≤ prev ∨ 2 * (lo - 1) * X.prod ≤ lo * (
      let succProd (L : List ℕ) := (L.map (fun x => x + 1)).prod
      succProd X)) →
(
    let opened (L : List ℕ) := L.filter (fun c => c != 5 && L.all (fun x => (x + 1) % c != 0))
    let succProd (L : List ℕ) := (L.map (fun x => x + 1)).prod
    let jOf (z N : ℕ) := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
    let lowA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) :=
      Nat.ble 5 N && Nat.blt
        ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
    let low (z : ℕ) (L : List ℕ) (N : ℕ) := lowA z (opened L) (succProd L) L.prod N
    let endpoint (lo k : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun start => start) (fun _ ih start => ih (2*start-1)) k lo
    low 53 X (endpoint lo steps) = true) →
(
    let opened (L : List ℕ) := L.filter (fun c => c != 5 && L.all (fun x => (x + 1) % c != 0))
    let subProds (N : ℕ) (l : List ℕ) := List.rec (motive := fun _ => List ℕ) [1]
      (fun c _ ih => ih ++ (ih.map (fun d => c*d)).filter (fun d => decide (d ≤ N))) l
    let candidates (z : ℕ) (O : List ℕ) (N : ℕ) :=
      (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
        (subProds (N / z ^ j) O).map (fun d =>
          2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
    let windows (lo k : ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ)
      (fun _ => []) (fun _ ih start => start :: ih (2*start-1)) k lo
    let certificate (X Y : List ℕ) (lo steps : ℕ) (choices factors : List ℕ) : Bool :=
      (windows lo steps).all fun N => (candidates 53 (opened X) N).all fun v =>
        X.contains v || Y.contains v || choices.contains v ||
        factors.any (fun d => decide (1 < d ∧ d < v ∧ v % d = 0))
    certificate X Y lo steps choices factors = true) → ∃ p ∈ choices, St (p :: X) (p+1))

include G

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n150
    (hs : St [131071, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 131072)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 131072 2
    [] [3, 7, 167, 19, 13, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n149
    (hs : St [131071, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 131072)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 131072 2
    [] [3, 7, 167, 5, 19, 11, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n148
    (hs : St [1048573, 524287, 107773, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n147
    (hs : St [524287, 107773, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 1
    [1048573] [3, 7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n148 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n146
    (hs : St [1048573, 524287, 131071, 107773, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n145
    (hs : St [524287, 131071, 107773, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 1
    [1048573] [3, 7, 11, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n146 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n144
    (hs : St [131071, 107773, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 131072)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 131072 3
    [524287] [3, 7, 11, 13, 19, 167, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n145 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n143
    (hs : St [107773, 53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 107774)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 107774 3
    [131071, 524287] [3, 7, 19, 11, 13, 167, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n144 G hs' blocked
  · exact min_gate_26407_n147 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n142
    (hs : St [53887, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 53888)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 53888 3
    [107773, 131071] [3, 7, 13, 5, 167, 73]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n143 G hs' blocked
  · exact min_gate_26407_n149 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n141
    (hs : St [46019263, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n140
    (hs : St [55181311, 33548287, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n139
    (hs : St [55181311, 46019263, 33548287, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n138
    (hs : St [46019263, 33548287, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 1
    [55181311] [3, 29, 7, 4481, 5, 19, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n139 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n137
    (hs : St [33548287, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 1
    [46019263, 55181311] [3, 7, 3061, 31, 29, 4481, 47, 5, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n138 G hs' blocked
  · exact min_gate_26407_n140 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n136
    (hs : St [111128671, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n135
    (hs : St [92045311, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n134
    (hs : St [92045311, 55181311, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n133
    (hs : St [55181311, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 1
    [92045311] [3, 7, 29, 5, 4481, 709, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n134 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n132
    (hs : St [152450047, 92045311, 55181311, 46019263, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n131
    (hs : St [111128671, 92045311, 55181311, 46019263, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n130
    (hs : St [92045311, 55181311, 46019263, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [111128671, 152450047] [3, 7, 211, 11, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n131 G hs' blocked
  · exact min_gate_26407_n132 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n129
    (hs : St [55181311, 46019263, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 1
    [92045311] [3, 29, 7, 4481, 19, 5, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n130 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n128
    (hs : St [46019263, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 1
    [55181311] [3, 29, 7, 4481, 19, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n129 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n127
    (hs : St [220725247, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n126
    (hs : St [152450047, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n125
    (hs : St [151371391, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n124
    (hs : St [152450047, 92045311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n123
    (hs : St [151371391, 92045311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n122
    (hs : St [92045311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [151371391, 152450047] [3, 7, 709, 211, 5, 19, 331, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n123 G hs' blocked
  · exact min_gate_26407_n124 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n121
    (hs : St [152450047, 55181311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n120
    (hs : St [252495391, 152450047, 92045311, 55181311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n119
    (hs : St [152450047, 92045311, 55181311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 409, 5, 11527, 61, 11, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n120 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n118
    (hs : St [92045311, 55181311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 709, 211, 11, 5, 7, 19, 331]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n119 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n117
    (hs : St [55181311, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 2
    [92045311, 152450047] [3, 7, 5, 4481, 709, 211, 331, 29, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n118 G hs' blocked
  · exact min_gate_26407_n121 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n116
    (hs : St [152450047, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n115
    (hs : St [151371391, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n114
    (hs : St [252495391, 152450047, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n113
    (hs : St [220725247, 152450047, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n112
    (hs : St [152450047, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [220725247, 252495391] [3, 7, 877, 409, 211, 61, 11, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n113 G hs' blocked
  · exact min_gate_26407_n114 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n111
    (hs : St [252495391, 151371391, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n110
    (hs : St [252495391, 152450047, 151371391, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n109
    (hs : St [152450047, 151371391, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 11423, 7, 211, 409, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n110 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n108
    (hs : St [151371391, 92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 1
    [152450047, 252495391] [3, 11, 7, 211, 61, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n109 G hs' blocked
  · exact min_gate_26407_n111 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n107
    (hs : St [92045311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [151371391, 152450047] [3, 7, 709, 211, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n108 G hs' blocked
  · exact min_gate_26407_n112 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n106
    (hs : St [252495391, 152450047, 55181311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n105
    (hs : St [152450047, 55181311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 61, 409, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n106 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n104
    (hs : St [252495391, 152450047, 92045311, 55181311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n103
    (hs : St [152450047, 92045311, 55181311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11423, 7, 211, 409, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n104 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n102
    (hs : St [92045311, 55181311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 709, 211, 11, 19, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n103 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n101
    (hs : St [55181311, 46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 2
    [92045311, 152450047] [3, 7, 4481, 709, 211, 5, 29, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n102 G hs' blocked
  · exact min_gate_26407_n105 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n100
    (hs : St [46019263, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 2
    [55181311, 92045311, 151371391, 152450047] [3, 7, 4481, 709, 19, 211, 29, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_26407_n101 G hs' blocked
  · exact min_gate_26407_n107 G hs' blocked
  · exact min_gate_26407_n115 G hs' blocked
  · exact min_gate_26407_n116 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n99
    (hs : St [220725247, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n98
    (hs : St [252495391, 152450047, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n97
    (hs : St [220725247, 152450047, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n96
    (hs : St [152450047, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [220725247, 252495391] [3, 7, 877, 211, 5, 19, 11527, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n97 G hs' blocked
  · exact min_gate_26407_n98 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n95
    (hs : St [252495391, 151371391, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n94
    (hs : St [252495391, 152450047, 151371391, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n93
    (hs : St [152450047, 151371391, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 409, 5, 11527, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n94 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n92
    (hs : St [151371391, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 1
    [152450047, 252495391] [3, 7, 211, 5, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n93 G hs' blocked
  · exact min_gate_26407_n95 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n91
    (hs : St [252495391, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n90
    (hs : St [220725247, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n89
    (hs : St [252495391, 152450047, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 7, 5, 4723, 61, 11527, 2053, 191, 23, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n88
    (hs : St [252495391, 220725247, 152450047, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 4723, 191, 7, 409, 2053, 11527, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n87
    (hs : St [220725247, 152450047, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 1
    [252495391] [3, 7, 191, 11, 11527, 61, 5, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n88 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n86
    (hs : St [152450047, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [220725247, 252495391] [3, 7, 877, 211, 61, 11527, 5, 19, 11, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n87 G hs' blocked
  · exact min_gate_26407_n89 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n85
    (hs : St [252495391, 151371391, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n84
    (hs : St [252495391, 152450047, 151371391, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 4723, 191, 7, 409, 2053, 11527, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n83
    (hs : St [152450047, 151371391, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 7, 211, 409, 5, 11527, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n84 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n82
    (hs : St [151371391, 92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 1
    [152450047, 252495391] [3, 11, 7, 211, 5, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n83 G hs' blocked
  · exact min_gate_26407_n85 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n81
    (hs : St [92045311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [151371391, 152450047, 220725247, 252495391] [3, 7, 5, 877, 211, 61, 11527, 19, 331, 23, 709, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_26407_n82 G hs' blocked
  · exact min_gate_26407_n86 G hs' blocked
  · exact min_gate_26407_n90 G hs' blocked
  · exact min_gate_26407_n91 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n80
    (hs : St [252495391, 152450047, 55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n79
    (hs : St [152450047, 55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 5, 11527, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n80 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n78
    (hs : St [252495391, 92045311, 55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 191, 7, 11527, 1031, 61, 2053, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n77
    (hs : St [252495391, 152450047, 92045311, 55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 4723, 191, 7, 2053, 11527, 1031, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n76
    (hs : St [152450047, 92045311, 55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 409, 5, 11527, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n77 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n75
    (hs : St [92045311, 55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391] [3, 7, 5, 211, 61, 11527, 331, 19, 11, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n76 G hs' blocked
  · exact min_gate_26407_n78 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n74
    (hs : St [55181311, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 2
    [92045311, 152450047] [3, 7, 5, 4481, 709, 211, 331, 29, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n75 G hs' blocked
  · exact min_gate_26407_n79 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n73
    (hs : St [252495391, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n72
    (hs : St [220725247, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n71
    (hs : St [252495391, 152450047, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 7, 191, 23, 2053, 2459, 61, 409, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n70
    (hs : St [252495391, 220725247, 152450047, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 7, 409, 2053, 2459, 61, 191, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n69
    (hs : St [220725247, 152450047, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 1
    [252495391] [3, 7, 11, 2459, 61, 191, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n70 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n68
    (hs : St [152450047, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [220725247, 252495391] [3, 7, 877, 211, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n69 G hs' blocked
  · exact min_gate_26407_n71 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n67
    (hs : St [252495391, 151371391, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n66
    (hs : St [252495391, 152450047, 151371391, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 7, 409, 2053, 2459, 61, 191, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n65
    (hs : St [152450047, 151371391, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 409, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n66 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n64
    (hs : St [151371391, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 1
    [152450047, 252495391] [3, 7, 211, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n65 G hs' blocked
  · exact min_gate_26407_n67 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n63
    (hs : St [252495391, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 7, 191, 23, 2459, 61, 2053, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n62
    (hs : St [252495391, 220725247, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 191, 7, 2053, 2459, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n61
    (hs : St [220725247, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 1
    [252495391] [3, 7, 191, 2459, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n62 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n60
    (hs : St [252495391, 152450047, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 7, 4723, 191, 23, 2053, 2459, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n59
    (hs : St [252495391, 220725247, 152450047, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 191, 7, 409, 2053, 2459, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n58
    (hs : St [220725247, 152450047, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 220725248)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 220725248 1
    [252495391] [3, 7, 191, 11, 2459, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n59 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n57
    (hs : St [152450047, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [220725247, 252495391] [3, 7, 877, 409, 211, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n58 G hs' blocked
  · exact min_gate_26407_n60 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n56
    (hs : St [252495391, 151371391, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 191, 7, 2053, 2459, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n55
    (hs : St [252495391, 152450047, 151371391, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 191, 7, 409, 2053, 2459, 61, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n54
    (hs : St [152450047, 151371391, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 7, 211, 409, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n55 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n53
    (hs : St [151371391, 92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 151371392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 151371392 1
    [152450047, 252495391] [3, 11, 7, 211, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n54 G hs' blocked
  · exact min_gate_26407_n56 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n52
    (hs : St [92045311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [151371391, 152450047, 220725247, 252495391] [3, 7, 877, 211, 61, 23, 2459, 709, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_26407_n53 G hs' blocked
  · exact min_gate_26407_n57 G hs' blocked
  · exact min_gate_26407_n61 G hs' blocked
  · exact min_gate_26407_n63 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n51
    (hs : St [252495391, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 191, 7, 1031, 2459, 61, 2053, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n50
    (hs : St [252495391, 152450047, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 7, 1031, 2053, 2459, 61, 191, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n49
    (hs : St [152450047, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 211, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n50 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n48
    (hs : St [252495391, 92045311, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 191, 7, 1031, 2459, 61, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n47
    (hs : St [252495391, 152450047, 92045311, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 2459, 4723, 191, 7, 2053, 1031, 61, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n46
    (hs : St [152450047, 92045311, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391] [3, 7, 211, 4723, 61, 1031, 233, 191, 11, 2459, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n47 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n45
    (hs : St [92045311, 55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391] [3, 7, 211, 61, 19, 2459, 11, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n46 G hs' blocked
  · exact min_gate_26407_n48 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n44
    (hs : St [55181311, 46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 55181312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55181312 3
    [92045311, 152450047, 252495391] [3, 7, 2459, 4481, 709, 211, 5, 61, 191, 1031, 29, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_26407_n45 G hs' blocked
  · exact min_gate_26407_n49 G hs' blocked
  · exact min_gate_26407_n51 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n43
    (hs : St [46019263, 13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 3
    [55181311, 92045311, 151371391, 152450047, 220725247, 252495391] [3, 7, 2459, 877, 4481, 709, 19, 211, 61, 23, 29, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_gate_26407_n44 G hs' blocked
  · exact min_gate_26407_n52 G hs' blocked
  · exact min_gate_26407_n64 G hs' blocked
  · exact min_gate_26407_n68 G hs' blocked
  · exact min_gate_26407_n72 G hs' blocked
  · exact min_gate_26407_n73 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n42
    (hs : St [13891081, 6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 4
    [46019263, 55181311, 92045311, 151371391, 152450047, 220725247] [3, 7, 5, 19, 709, 4481, 11, 211, 47, 2999, 331, 3061, 163, 31, 29, 2333]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_gate_26407_n43 G hs' blocked
  · exact min_gate_26407_n74 G hs' blocked
  · exact min_gate_26407_n81 G hs' blocked
  · exact min_gate_26407_n92 G hs' blocked
  · exact min_gate_26407_n96 G hs' blocked
  · exact min_gate_26407_n99 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n41
    (hs : St [6945541, 3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 5
    [13891081, 46019263, 55181311, 92045311, 151371391, 152450047, 220725247] [3, 7, 5, 13, 19, 47, 709, 11423, 2267, 83, 163, 2999, 331, 3061, 211, 2333, 4481, 29, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_gate_26407_n42 G hs' blocked
  · exact min_gate_26407_n100 G hs' blocked
  · exact min_gate_26407_n117 G hs' blocked
  · exact min_gate_26407_n122 G hs' blocked
  · exact min_gate_26407_n125 G hs' blocked
  · exact min_gate_26407_n126 G hs' blocked
  · exact min_gate_26407_n127 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n40
    (hs : St [3472771, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 5
    [6945541, 46019263, 55181311, 92045311, 111128671] [3, 7, 5, 19, 47, 13, 709, 4481, 29, 2999, 2267, 83, 3061, 163, 31, 2333, 883]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact min_gate_26407_n41 G hs' blocked
  · exact min_gate_26407_n128 G hs' blocked
  · exact min_gate_26407_n133 G hs' blocked
  · exact min_gate_26407_n135 G hs' blocked
  · exact min_gate_26407_n136 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n39
    (hs : St [92045311, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n38
    (hs : St [46019263, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 1
    [] [3, 29, 61, 7, 19, 4481, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n37
    (hs : St [92045311, 33548287, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n36
    (hs : St [46019263, 33548287, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 1
    [] [3, 29, 7, 4481, 5, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n35
    (hs : St [33548287, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 2
    [46019263, 92045311] [3, 7, 4481, 709, 5, 331, 643, 3061, 29, 31, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n36 G hs' blocked
  · exact min_gate_26407_n37 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n34
    (hs : St [252495391, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 5231, 191, 7, 11527, 37, 61, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n33
    (hs : St [252495391, 152450047, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 5231, 191, 7, 2053, 11527, 61, 409, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n32
    (hs : St [152450047, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391] [3, 5, 7, 5231, 211, 61, 11527, 233, 191, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n33 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n31
    (hs : St [252495391, 111128671, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 191, 7, 11527, 61, 2053, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n30
    (hs : St [252495391, 152450047, 111128671, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 5, 29, 61, 179, 11527, 2053, 191, 233, 53, 11, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n29
    (hs : St [152450047, 111128671, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391] [3, 5, 191, 7, 211, 61, 11527, 233, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n30 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n28
    (hs : St [111128671, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 2
    [152450047, 252495391] [3, 7, 191, 5, 211, 61, 11527, 331, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n29 G hs' blocked
  · exact min_gate_26407_n31 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n27
    (hs : St [252495391, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 5231, 191, 7, 11527, 61, 2053, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n26
    (hs : St [252495391, 152450047, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 5, 5231, 29, 61, 179, 11527, 2053, 191, 233, 11, 137, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n25
    (hs : St [152450047, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391] [3, 5, 7, 5231, 211, 61, 11527, 233, 191, 11, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n26 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n24
    (hs : St [252495391, 111128671, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 5, 29, 61, 179, 11527, 2053, 37, 191, 233, 11, 53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n23
    (hs : St [252495391, 152450047, 111128671, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 5, 29, 61, 179, 11527, 2053, 191, 233, 53, 11, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n22
    (hs : St [152450047, 111128671, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391] [3, 5, 191, 7, 211, 61, 11527, 233, 11, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n23 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n21
    (hs : St [111128671, 92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 3
    [152450047, 252495391] [3, 7, 5, 191, 29, 211, 61, 179, 11527, 331, 233, 53, 37, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n22 G hs' blocked
  · exact min_gate_26407_n24 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n20
    (hs : St [92045311, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 3
    [111128671, 152450047, 252495391] [3, 7, 5, 709, 5231, 29, 211, 61, 179, 11527, 37, 643, 331, 233, 191, 137, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_26407_n21 G hs' blocked
  · exact min_gate_26407_n25 G hs' blocked
  · exact min_gate_26407_n27 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n19
    (hs : St [252495391, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 5231, 29, 61, 179, 2053, 37, 233, 11, 137, 2459, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n18
    (hs : St [252495391, 152450047, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 2459, 5231, 29, 61, 179, 2053, 233, 11, 137, 37, 191, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n17
    (hs : St [152450047, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391] [3, 7, 2459, 5231, 211, 61, 233, 191, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n18 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n16
    (hs : St [252495391, 111128671, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 2459, 29, 61, 179, 2053, 37, 191, 233, 11, 53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n15
    (hs : St [252495391, 152450047, 111128671, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 2459, 29, 61, 179, 2053, 37, 233, 11, 53, 191, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n14
    (hs : St [152450047, 111128671, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 3
    [252495391] [3, 7, 191, 2459, 11, 29, 211, 61, 179, 5, 233, 53, 19, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n15 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n13
    (hs : St [111128671, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 3
    [152450047, 252495391] [3, 7, 191, 2459, 29, 211, 61, 179, 233, 53, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n14 G hs' blocked
  · exact min_gate_26407_n16 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n12
    (hs : St [252495391, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 2459, 5231, 29, 61, 179, 2053, 191, 233, 11, 137, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n11
    (hs : St [252495391, 152450047, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 2459, 5231, 29, 61, 179, 2053, 233, 11, 137, 37, 191, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n10
    (hs : St [152450047, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 3
    [252495391] [3, 7, 11, 2459, 5231, 29, 211, 61, 179, 5, 233, 191, 137, 19, 37, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n11 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n9
    (hs : St [252495391, 111128671, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [] [3, 7, 2459, 29, 61, 179, 2053, 37, 191, 233, 11, 53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n8
    (hs : St [252495391, 152450047, 111128671, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 3
    [] [3, 7, 11, 5, 2459, 29, 577, 61, 179, 2053, 37, 191, 233, 19, 53, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n7
    (hs : St [152450047, 111128671, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 3
    [252495391] [3, 7, 11, 191, 29, 211, 61, 179, 37, 5, 233, 53, 19, 2459, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_26407_n8 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n6
    (hs : St [111128671, 92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 3
    [152450047, 252495391] [3, 7, 191, 29, 211, 61, 179, 37, 233, 53, 2459, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_26407_n7 G hs' blocked
  · exact min_gate_26407_n9 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n5
    (hs : St [92045311, 46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 3
    [111128671, 152450047, 252495391] [3, 7, 709, 5231, 29, 211, 61, 179, 37, 643, 233, 191, 137, 2459, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_26407_n6 G hs' blocked
  · exact min_gate_26407_n10 G hs' blocked
  · exact min_gate_26407_n12 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n4
    (hs : St [46019263, 3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 46019264)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 46019264 4
    [92045311, 111128671, 152450047, 252495391] [3, 7, 29, 2459, 4481, 709, 5231, 211, 61, 179, 37, 643, 233, 191, 137, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_26407_n5 G hs' blocked
  · exact min_gate_26407_n13 G hs' blocked
  · exact min_gate_26407_n17 G hs' blocked
  · exact min_gate_26407_n19 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n3
    (hs : St [3472771, 3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 11209534 5
    [46019263, 92045311, 111128671, 152450047, 252495391] [3, 7, 5, 4481, 709, 211, 61, 2999, 11527, 643, 331, 3061, 163, 31, 29, 2333]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact min_gate_26407_n4 G hs' blocked
  · exact min_gate_26407_n20 G hs' blocked
  · exact min_gate_26407_n28 G hs' blocked
  · exact min_gate_26407_n32 G hs' blocked
  · exact min_gate_26407_n34 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n2
    (hs : St [3448831, 13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 5
    [3472771, 33548287, 46019263, 92045311] [3, 7, 5, 19, 709, 4481, 29, 2999, 13, 61, 643, 3061, 47, 163, 31, 2333, 241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_26407_n3 G hs' blocked
  · exact min_gate_26407_n35 G hs' blocked
  · exact min_gate_26407_n38 G hs' blocked
  · exact min_gate_26407_n39 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_26407_n1
    (hs : St [13567, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13568)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1498986 5
    [3448831, 3472771, 33548287, 46019263] [3, 7, 5, 11, 47, 19, 13, 2333, 2999, 2267, 883, 83, 701, 29, 3061, 163, 233, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_26407_n2 G hs' blocked
  · exact min_gate_26407_n40 G hs' blocked
  · exact min_gate_26407_n137 G hs' blocked
  · exact min_gate_26407_n141 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem min_gate_26407
    (hs : St [3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3)
    (blocked : ∀ p ∈ ([26407, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13446 5
    [13567, 53887, 131071] [3, 7, 73, 19, 149, 13, 23, 167, 181]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_26407_n1 G hs' blocked
  · exact min_gate_26407_n142 G hs' blocked
  · exact min_gate_26407_n150 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n150
    (hs : St [862207, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n149
    (hs : St [1048573, 524287, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n148
    (hs : St [862207, 524287, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n147
    (hs : St [524287, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 1
    [862207, 1048573] [3, 11, 83]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n148 G hs' blocked
  · exact min_gate_53887_n149 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n146
    (hs : St [1724413, 862207, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n145
    (hs : St [1438207, 862207, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n144
    (hs : St [862207, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 1
    [1438207, 1724413] [3, 13, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n145 G hs' blocked
  · exact min_gate_53887_n146 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n143
    (hs : St [1048573, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n142
    (hs : St [1724413, 862207, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n141
    (hs : St [1438207, 862207, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n140
    (hs : St [1724413, 1048573, 862207, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n139
    (hs : St [1438207, 1048573, 862207, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n138
    (hs : St [1048573, 862207, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 1
    [1438207, 1724413] [3, 233, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n139 G hs' blocked
  · exact min_gate_53887_n140 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n137
    (hs : St [862207, 524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 1
    [1048573, 1438207, 1724413] [3, 13, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n138 G hs' blocked
  · exact min_gate_53887_n141 G hs' blocked
  · exact min_gate_53887_n142 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n136
    (hs : St [524287, 131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 1
    [862207, 1048573] [3, 11, 13, 83]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n137 G hs' blocked
  · exact min_gate_53887_n143 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n135
    (hs : St [131071, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 131072)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 131072 3
    [524287, 862207] [3, 11, 7, 13, 19, 5, 83, 167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n136 G hs' blocked
  · exact min_gate_53887_n144 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n134
    (hs : St [1438207, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [] [3, 7, 233, 29, 19, 709, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n133
    (hs : St [1724413, 862207, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n132
    (hs : St [1724413, 1438207, 862207, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n131
    (hs : St [1438207, 862207, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [1724413] [3, 7, 233, 29, 709, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n132 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n130
    (hs : St [862207, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 1
    [1438207, 1724413] [3, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n131 G hs' blocked
  · exact min_gate_53887_n133 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n129
    (hs : St [1438207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [] [3, 7, 233, 29, 19, 709, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n128
    (hs : St [1438207, 1048573, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [] [3, 5, 7, 233, 29, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n127
    (hs : St [1048573, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 1
    [1438207] [3, 5, 11, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n128 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n126
    (hs : St [1724413, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 1
    [] [3, 7, 29, 5, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n125
    (hs : St [1724413, 1438207, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 1
    [] [3, 7, 233, 29, 5, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n124
    (hs : St [1438207, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [1724413] [3, 7, 233, 29, 709, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n125 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n123
    (hs : St [1724413, 1048573, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 1
    [] [3, 5, 29, 7, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n122
    (hs : St [1724413, 1438207, 1048573, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 1
    [] [3, 5, 233, 29, 709, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n121
    (hs : St [1438207, 1048573, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [1724413] [3, 5, 233, 29, 7, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n122 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n120
    (hs : St [1048573, 862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 1
    [1438207, 1724413] [3, 5, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n121 G hs' blocked
  · exact min_gate_53887_n123 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n119
    (hs : St [862207, 524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 1
    [1048573, 1438207, 1724413] [3, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n120 G hs' blocked
  · exact min_gate_53887_n124 G hs' blocked
  · exact min_gate_53887_n126 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n118
    (hs : St [524287, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 2
    [862207, 1048573, 1438207] [3, 11, 5, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n119 G hs' blocked
  · exact min_gate_53887_n127 G hs' blocked
  · exact min_gate_53887_n129 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n117
    (hs : St [4194271, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n116
    (hs : St [3472771, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n115
    (hs : St [3448831, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n114
    (hs : St [4194271, 1438207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n113
    (hs : St [3472771, 1438207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n112
    (hs : St [3448831, 1438207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n111
    (hs : St [1438207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3448831, 3472771, 4194271] [3, 7, 5, 883, 29, 233, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n112 G hs' blocked
  · exact min_gate_53887_n113 G hs' blocked
  · exact min_gate_53887_n114 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n110
    (hs : St [1724413, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 1
    [] [3, 29, 5, 7, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n109
    (hs : St [4194271, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n108
    (hs : St [6945541, 3472771, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n107
    (hs : St [4194271, 3472771, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n106
    (hs : St [3472771, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n107 G hs' blocked
  · exact min_gate_53887_n108 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n105
    (hs : St [4194271, 1724413, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n104
    (hs : St [6945541, 3472771, 1724413, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n103
    (hs : St [4194271, 3472771, 1724413, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n102
    (hs : St [3472771, 1724413, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n103 G hs' blocked
  · exact min_gate_53887_n104 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n101
    (hs : St [1724413, 1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 2
    [3472771, 4194271] [3, 7, 191, 29, 233, 5, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n102 G hs' blocked
  · exact min_gate_53887_n105 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n100
    (hs : St [1438207, 862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [1724413, 3472771, 4194271] [3, 7, 233, 29, 709, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n101 G hs' blocked
  · exact min_gate_53887_n106 G hs' blocked
  · exact min_gate_53887_n109 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n99
    (hs : St [862207, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 2
    [1438207, 1724413] [3, 7, 233, 29, 13, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n100 G hs' blocked
  · exact min_gate_53887_n110 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n98
    (hs : St [4194271, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n97
    (hs : St [6945541, 3472771, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n96
    (hs : St [4194271, 3472771, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n95
    (hs : St [3472771, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 883, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n96 G hs' blocked
  · exact min_gate_53887_n97 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n94
    (hs : St [4194271, 3448831, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n93
    (hs : St [6945541, 3472771, 3448831, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n92
    (hs : St [4194271, 3472771, 3448831, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n91
    (hs : St [3472771, 3448831, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 5, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n92 G hs' blocked
  · exact min_gate_53887_n93 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n90
    (hs : St [3448831, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 1
    [3472771, 4194271] [3, 7, 5, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n91 G hs' blocked
  · exact min_gate_53887_n94 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n89
    (hs : St [4194271, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n88
    (hs : St [6945541, 3472771, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n87
    (hs : St [6945541, 4194271, 3472771, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n86
    (hs : St [4194271, 3472771, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 883, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n87 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n85
    (hs : St [3472771, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 883, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n86 G hs' blocked
  · exact min_gate_53887_n88 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n84
    (hs : St [4194271, 3448831, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 191, 5, 241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n83
    (hs : St [6945541, 3472771, 3448831, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n82
    (hs : St [6945541, 4194271, 3472771, 3448831, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n81
    (hs : St [4194271, 3472771, 3448831, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 191, 5, 241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n82 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n80
    (hs : St [3472771, 3448831, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 5, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n81 G hs' blocked
  · exact min_gate_53887_n83 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n79
    (hs : St [3448831, 1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 1
    [3472771, 4194271] [3, 7, 5, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n80 G hs' blocked
  · exact min_gate_53887_n84 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n78
    (hs : St [1438207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3448831, 3472771, 4194271] [3, 5, 7, 883, 29, 233, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n79 G hs' blocked
  · exact min_gate_53887_n85 G hs' blocked
  · exact min_gate_53887_n89 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n77
    (hs : St [4194271, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n76
    (hs : St [6945541, 3472771, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n75
    (hs : St [6945541, 4194271, 3472771, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n74
    (hs : St [4194271, 3472771, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 883, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n75 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n73
    (hs : St [3472771, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 883, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n74 G hs' blocked
  · exact min_gate_53887_n76 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n72
    (hs : St [4194271, 3448831, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n71
    (hs : St [6945541, 3472771, 3448831, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n70
    (hs : St [6945541, 4194271, 3472771, 3448831, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n69
    (hs : St [4194271, 3472771, 3448831, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n70 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n68
    (hs : St [3472771, 3448831, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n69 G hs' blocked
  · exact min_gate_53887_n71 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n67
    (hs : St [3448831, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 1
    [3472771, 4194271] [3, 7, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n68 G hs' blocked
  · exact min_gate_53887_n72 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n66
    (hs : St [4194271, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 883, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n65
    (hs : St [6945541, 3472771, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n64
    (hs : St [6945541, 4194271, 3472771, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n63
    (hs : St [4194271, 3472771, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 883, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n64 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n62
    (hs : St [3472771, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 883, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n63 G hs' blocked
  · exact min_gate_53887_n65 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n61
    (hs : St [4194271, 3448831, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 191, 241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n60
    (hs : St [6945541, 3472771, 3448831, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n59
    (hs : St [6945541, 4194271, 3472771, 3448831, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n58
    (hs : St [4194271, 3472771, 3448831, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 191, 241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n59 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n57
    (hs : St [3472771, 3448831, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n58 G hs' blocked
  · exact min_gate_53887_n60 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n56
    (hs : St [3448831, 1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3448832)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3448832 1
    [3472771, 4194271] [3, 7, 241, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n57 G hs' blocked
  · exact min_gate_53887_n61 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n55
    (hs : St [1438207, 1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3448831, 3472771, 4194271] [3, 5, 7, 883, 29, 233, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n56 G hs' blocked
  · exact min_gate_53887_n62 G hs' blocked
  · exact min_gate_53887_n66 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n54
    (hs : St [1048573, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 2
    [1438207, 3448831, 3472771, 4194271] [3, 5, 7, 11, 29, 233, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_53887_n55 G hs' blocked
  · exact min_gate_53887_n67 G hs' blocked
  · exact min_gate_53887_n73 G hs' blocked
  · exact min_gate_53887_n77 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n53
    (hs : St [4194271, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n52
    (hs : St [6945541, 3472771, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n51
    (hs : St [6945541, 4194271, 3472771, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n50
    (hs : St [4194271, 3472771, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 5, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n51 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n49
    (hs : St [3472771, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 5, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n50 G hs' blocked
  · exact min_gate_53887_n52 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n48
    (hs : St [4194271, 1724413, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n47
    (hs : St [6945541, 3472771, 1724413, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n46
    (hs : St [6945541, 4194271, 3472771, 1724413, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n45
    (hs : St [4194271, 3472771, 1724413, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n46 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n44
    (hs : St [3472771, 1724413, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n45 G hs' blocked
  · exact min_gate_53887_n47 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n43
    (hs : St [1724413, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 2
    [3472771, 4194271] [3, 7, 5, 191, 29, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n44 G hs' blocked
  · exact min_gate_53887_n48 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n42
    (hs : St [4194271, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n41
    (hs : St [6945541, 3472771, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n40
    (hs : St [6945541, 4194271, 3472771, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n39
    (hs : St [4194271, 3472771, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 5, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n40 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n38
    (hs : St [3472771, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n39 G hs' blocked
  · exact min_gate_53887_n41 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n37
    (hs : St [4194271, 1724413, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n36
    (hs : St [6945541, 3472771, 1724413, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n35
    (hs : St [6945541, 4194271, 3472771, 1724413, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n34
    (hs : St [4194271, 3472771, 1724413, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n35 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n33
    (hs : St [3472771, 1724413, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n34 G hs' blocked
  · exact min_gate_53887_n36 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n32
    (hs : St [1724413, 1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 2
    [3472771, 4194271] [3, 7, 5, 191, 29, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n33 G hs' blocked
  · exact min_gate_53887_n37 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n31
    (hs : St [1438207, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [1724413, 3472771, 4194271] [3, 5, 7, 29, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n32 G hs' blocked
  · exact min_gate_53887_n38 G hs' blocked
  · exact min_gate_53887_n42 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n30
    (hs : St [4194271, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n29
    (hs : St [6945541, 3472771, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n28
    (hs : St [6945541, 4194271, 3472771, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n27
    (hs : St [4194271, 3472771, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n28 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n26
    (hs : St [3472771, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n27 G hs' blocked
  · exact min_gate_53887_n29 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n25
    (hs : St [4194271, 1724413, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n24
    (hs : St [6945541, 3472771, 1724413, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n23
    (hs : St [6945541, 4194271, 3472771, 1724413, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n22
    (hs : St [4194271, 3472771, 1724413, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n23 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n21
    (hs : St [3472771, 1724413, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n22 G hs' blocked
  · exact min_gate_53887_n24 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n20
    (hs : St [1724413, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 2
    [3472771, 4194271] [3, 7, 5, 191, 29, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n21 G hs' blocked
  · exact min_gate_53887_n25 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n19
    (hs : St [4194271, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n18
    (hs : St [6945541, 3472771, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n17
    (hs : St [6945541, 4194271, 3472771, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n16
    (hs : St [4194271, 3472771, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 191, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n17 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n15
    (hs : St [3472771, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 6945541] [3, 7, 5, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n16 G hs' blocked
  · exact min_gate_53887_n18 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n14
    (hs : St [4194271, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [] [3, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n13
    (hs : St [13891081, 6945541, 3472771, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n12
    (hs : St [6945541, 3472771, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 1
    [13891081] [3, 5, 7, 43, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n13 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n11
    (hs : St [13891081, 6945541, 4194271, 3472771, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n10
    (hs : St [6945541, 4194271, 3472771, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 1
    [13891081] [3, 7, 5, 43, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n11 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n9
    (hs : St [4194271, 3472771, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [6945541] [3, 7, 191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_53887_n10 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n8
    (hs : St [3472771, 1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 2
    [4194271, 6945541] [3, 7, 5, 191, 47, 43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n9 G hs' blocked
  · exact min_gate_53887_n12 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n7
    (hs : St [1724413, 1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1724414)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1724414 2
    [3472771, 4194271] [3, 7, 5, 191, 29, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_53887_n8 G hs' blocked
  · exact min_gate_53887_n14 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n6
    (hs : St [1438207, 1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 3
    [1724413, 3472771, 4194271] [3, 7, 5, 191, 29, 47, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_53887_n7 G hs' blocked
  · exact min_gate_53887_n15 G hs' blocked
  · exact min_gate_53887_n19 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n5
    (hs : St [1048573, 862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 3
    [1438207, 1724413, 3472771, 4194271] [3, 7, 5, 191, 29, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_53887_n6 G hs' blocked
  · exact min_gate_53887_n20 G hs' blocked
  · exact min_gate_53887_n26 G hs' blocked
  · exact min_gate_53887_n30 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n4
    (hs : St [862207, 524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 862208)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 862208 3
    [1048573, 1438207, 1724413, 3472771, 4194271] [3, 5, 7, 191, 11, 29, 13, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact min_gate_53887_n5 G hs' blocked
  · exact min_gate_53887_n31 G hs' blocked
  · exact min_gate_53887_n43 G hs' blocked
  · exact min_gate_53887_n49 G hs' blocked
  · exact min_gate_53887_n53 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n3
    (hs : St [524287, 131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 3
    [862207, 1048573, 1438207, 3448831, 3472771, 4194271] [3, 11, 5, 7, 29, 13, 233, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_gate_53887_n4 G hs' blocked
  · exact min_gate_53887_n54 G hs' blocked
  · exact min_gate_53887_n78 G hs' blocked
  · exact min_gate_53887_n90 G hs' blocked
  · exact min_gate_53887_n95 G hs' blocked
  · exact min_gate_53887_n98 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n2
    (hs : St [131071, 52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 131072)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 131072 5
    [524287, 862207, 1438207, 3448831, 3472771, 4194271] [3, 7, 11, 19, 13, 5, 29, 167, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_gate_53887_n3 G hs' blocked
  · exact min_gate_53887_n99 G hs' blocked
  · exact min_gate_53887_n111 G hs' blocked
  · exact min_gate_53887_n115 G hs' blocked
  · exact min_gate_53887_n116 G hs' blocked
  · exact min_gate_53887_n117 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_53887_n1
    (hs : St [52813, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 52814)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 56915 5
    [131071, 524287, 862207, 1438207] [3, 7, 11, 5, 19, 149, 13, 167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_53887_n2 G hs' blocked
  · exact min_gate_53887_n118 G hs' blocked
  · exact min_gate_53887_n130 G hs' blocked
  · exact min_gate_53887_n134 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem min_gate_53887
    (hs : St [26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3)
    (blocked : ∀ p ∈ ([53887, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 27394 5
    [52813, 131071, 524287, 862207] [3, 7, 11, 19, 149, 5, 13, 167, 83, 181]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_53887_n1 G hs' blocked
  · exact min_gate_53887_n135 G hs' blocked
  · exact min_gate_53887_n147 G hs' blocked
  · exact min_gate_53887_n150 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n35
    (hs : St [1438207, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n34
    (hs : St [1438207, 524287, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [] [3, 7, 233, 29, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n33
    (hs : St [1438207, 1048573, 524287, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [] [3, 233, 29, 5, 19, 7, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n32
    (hs : St [1048573, 524287, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 1
    [1438207] [3, 233, 5, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_107773_n33 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n31
    (hs : St [524287, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 2
    [1048573, 1438207] [3, 11, 233, 19, 83]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_107773_n32 G hs' blocked
  · exact min_gate_107773_n34 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n30
    (hs : St [4194271, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n29
    (hs : St [3472771, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n28
    (hs : St [1438207, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 1
    [] [3, 233, 29, 19, 7, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n27
    (hs : St [4194271, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n26
    (hs : St [3472771, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n25
    (hs : St [5598283, 1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n24
    (hs : St [4194271, 1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n23
    (hs : St [6945541, 3472771, 1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n22
    (hs : St [5598283, 3472771, 1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n21
    (hs : St [4194271, 3472771, 1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n20
    (hs : St [3472771, 1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 5598283, 6945541] [3, 5, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n21 G hs' blocked
  · exact min_gate_107773_n22 G hs' blocked
  · exact min_gate_107773_n23 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n19
    (hs : St [1438207, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3472771, 4194271, 5598283] [3, 5, 7, 29, 19, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n20 G hs' blocked
  · exact min_gate_107773_n24 G hs' blocked
  · exact min_gate_107773_n25 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n18
    (hs : St [4194271, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n17
    (hs : St [6945541, 3472771, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n16
    (hs : St [5598283, 3472771, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n15
    (hs : St [4194271, 3472771, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n14
    (hs : St [3472771, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 5598283, 6945541] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n15 G hs' blocked
  · exact min_gate_107773_n16 G hs' blocked
  · exact min_gate_107773_n17 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n13
    (hs : St [5598283, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n12
    (hs : St [5598283, 4194271, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n11
    (hs : St [4194271, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [5598283] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_107773_n12 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n10
    (hs : St [6945541, 3472771, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n9
    (hs : St [5598283, 3472771, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n8
    (hs : St [6945541, 4194271, 3472771, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n7
    (hs : St [5598283, 4194271, 3472771, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n6
    (hs : St [4194271, 3472771, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 1
    [5598283, 6945541] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_107773_n7 G hs' blocked
  · exact min_gate_107773_n8 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n5
    (hs : St [3472771, 1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [4194271, 5598283, 6945541] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n6 G hs' blocked
  · exact min_gate_107773_n9 G hs' blocked
  · exact min_gate_107773_n10 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n4
    (hs : St [1438207, 1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3472771, 4194271, 5598283] [3, 5, 7, 29, 19, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n5 G hs' blocked
  · exact min_gate_107773_n11 G hs' blocked
  · exact min_gate_107773_n13 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n3
    (hs : St [1048573, 524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 2
    [1438207, 3472771, 4194271] [3, 7, 5, 233, 29, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n4 G hs' blocked
  · exact min_gate_107773_n14 G hs' blocked
  · exact min_gate_107773_n18 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n2
    (hs : St [524287, 131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 3
    [1048573, 1438207, 3472771, 4194271] [3, 5, 7, 11, 29, 13, 19, 83, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_107773_n3 G hs' blocked
  · exact min_gate_107773_n19 G hs' blocked
  · exact min_gate_107773_n26 G hs' blocked
  · exact min_gate_107773_n27 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_107773_n1
    (hs : St [131071, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 131072)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 131072 5
    [524287, 1438207, 3472771, 4194271] [3, 5, 11, 19, 7, 13, 29, 83, 167, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_107773_n2 G hs' blocked
  · exact min_gate_107773_n28 G hs' blocked
  · exact min_gate_107773_n29 G hs' blocked
  · exact min_gate_107773_n30 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem min_gate_107773
    (hs : St [53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3)
    (blocked : ∀ p ∈ ([107773, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 55718 5
    [131071, 524287, 1438207] [3, 7, 19, 11, 5, 13, 83, 167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_107773_n1 G hs' blocked
  · exact min_gate_107773_n31 G hs' blocked
  · exact min_gate_107773_n35 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n24
    (hs : St [3472771, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n23
    (hs : St [5598283, 1438207, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n22
    (hs : St [3472771, 1438207, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n21
    (hs : St [1438207, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3472771, 5598283] [3, 7, 5, 233, 29, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n22 G hs' blocked
  · exact min_gate_131071_n23 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n20
    (hs : St [6945541, 3472771, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n19
    (hs : St [5598283, 3472771, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n18
    (hs : St [3472771, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [5598283, 6945541] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n19 G hs' blocked
  · exact min_gate_131071_n20 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n17
    (hs : St [5598283, 1438207, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n16
    (hs : St [6945541, 3472771, 1438207, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n15
    (hs : St [5598283, 3472771, 1438207, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n14
    (hs : St [3472771, 1438207, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [5598283, 6945541] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n15 G hs' blocked
  · exact min_gate_131071_n16 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n13
    (hs : St [1438207, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3472771, 5598283] [3, 5, 7, 29, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n14 G hs' blocked
  · exact min_gate_131071_n17 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n12
    (hs : St [5598283, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n11
    (hs : St [6945541, 3472771, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n10
    (hs : St [5598283, 3472771, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n9
    (hs : St [3472771, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [5598283, 6945541] [3, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n10 G hs' blocked
  · exact min_gate_131071_n11 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n8
    (hs : St [5598283, 1438207, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 1
    [] [7, 3, 47, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n7
    (hs : St [6945541, 3472771, 1438207, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n6
    (hs : St [6945541, 5598283, 3472771, 1438207, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n5
    (hs : St [5598283, 3472771, 1438207, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 1
    [6945541] [7, 3, 47, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_131071_n6 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n4
    (hs : St [3472771, 1438207, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 1
    [5598283, 6945541] [3, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n5 G hs' blocked
  · exact min_gate_131071_n7 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n3
    (hs : St [1438207, 1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1438208)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1438208 2
    [3472771, 5598283] [3, 5, 7, 29, 233, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_131071_n4 G hs' blocked
  · exact min_gate_131071_n8 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n2
    (hs : St [1048573, 524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 1048574)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 1048574 3
    [1438207, 3472771, 5598283] [3, 7, 5, 29, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_131071_n3 G hs' blocked
  · exact min_gate_131071_n9 G hs' blocked
  · exact min_gate_131071_n12 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_131071_n1
    (hs : St [524287, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 524288)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 524288 3
    [1048573, 1438207, 3472771] [3, 5, 7, 11, 29, 83, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_131071_n2 G hs' blocked
  · exact min_gate_131071_n13 G hs' blocked
  · exact min_gate_131071_n18 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem min_gate_131071
    (hs : St [107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3)
    (blocked : ∀ p ∈ ([131071, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 115357 5
    [524287, 1438207, 3472771] [3, 5, 7, 11, 19, 13, 29, 83, 167, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_131071_n1 G hs' blocked
  · exact min_gate_131071_n21 G hs' blocked
  · exact min_gate_131071_n24 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n143
    (hs : St [33548287, 13520383, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n142
    (hs : St [13520383, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 2
    [33548287] [3, 5, 7, 409, 2999, 3061, 31, 3407, 71, 163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n143 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n141
    (hs : St [33548287, 5598283, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 1
    [] [3, 3061, 29, 4481, 43, 31, 397, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n140
    (hs : St [5598283, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 3
    [33548287] [3, 7, 5, 409, 2999, 43, 3061, 163, 47, 31, 3407, 71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n141 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n139
    (hs : St [33554167, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 5, 3061, 31, 29, 4481, 17, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n138
    (hs : St [33554167, 33548287, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 5, 3061, 31, 29, 4481, 17, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n137
    (hs : St [33548287, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 1
    [33554167] [3, 5, 3061, 29, 31, 4481, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n138 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n136
    (hs : St [33554167, 13520383, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 3061, 31, 29, 4481, 5, 17, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n135
    (hs : St [33554167, 33548287, 13520383, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 3061, 31, 29, 4481, 17, 397, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n134
    (hs : St [33548287, 13520383, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 1
    [33554167] [3, 3061, 31, 4481, 5, 397, 29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n135 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n133
    (hs : St [13520383, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 2
    [33548287, 33554167] [3, 5, 7, 2999, 3061, 163, 31, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n134 G hs' blocked
  · exact min_gate_1438207_n136 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n132
    (hs : St [33554167, 5598283, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 3061, 29, 4481, 5, 17, 43, 31, 61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n131
    (hs : St [33554167, 33548287, 5598283, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 3061, 29, 4481, 17, 43, 31, 397, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n130
    (hs : St [33548287, 5598283, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 1
    [33554167] [3, 3061, 31, 4481, 43, 29, 397, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n131 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n129
    (hs : St [5598283, 4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 4
    [33548287, 33554167] [3, 7, 5, 4481, 2999, 61, 43, 3061, 163, 47, 31, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n130 G hs' blocked
  · exact min_gate_1438207_n132 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n128
    (hs : St [4194271, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 4
    [5598283, 13520383, 33548287, 33554167] [3, 7, 5, 4481, 2999, 61, 3061, 47, 163, 31, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n129 G hs' blocked
  · exact min_gate_1438207_n133 G hs' blocked
  · exact min_gate_1438207_n137 G hs' blocked
  · exact min_gate_1438207_n139 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n127
    (hs : St [13520383, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 2
    [] [3, 5, 7, 409, 2999, 3061, 31, 3407, 71, 163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n126
    (hs : St [13891081, 6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 2
    [] [3, 5, 11, 409, 2999, 7, 3061, 163, 31, 71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n125
    (hs : St [108163063, 13891081, 13520383, 6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n124
    (hs : St [92045311, 13891081, 13520383, 6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n123
    (hs : St [67108351, 13891081, 13520383, 6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n122
    (hs : St [13891081, 13520383, 6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 3
    [67108351, 92045311, 108163063] [3, 5, 7, 4481, 11, 409, 2999, 3061, 31, 29, 71, 163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n123 G hs' blocked
  · exact min_gate_1438207_n124 G hs' blocked
  · exact min_gate_1438207_n125 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n121
    (hs : St [13520383, 6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 2
    [13891081] [3, 5, 409, 2999, 71, 7, 3061, 163, 3407, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n122 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n120
    (hs : St [6945541, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 3
    [13520383, 13891081] [3, 5, 7, 409, 2999, 3061, 163, 31, 3407, 71, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n121 G hs' blocked
  · exact min_gate_1438207_n126 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n119
    (hs : St [67108351, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n118
    (hs : St [92045311, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n117
    (hs : St [92045311, 67108351, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n116
    (hs : St [67108351, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 1
    [92045311] [3, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n117 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n115
    (hs : St [92045311, 13891081, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n114
    (hs : St [152450047, 92045311, 67108351, 13891081, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n113
    (hs : St [92045311, 67108351, 13891081, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 7, 11, 31, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n114 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n112
    (hs : St [67108351, 13891081, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 1
    [92045311] [3, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n113 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n111
    (hs : St [13891081, 6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 3
    [67108351, 92045311] [3, 7, 5, 4481, 11, 409, 2999, 43, 3061, 31, 29, 71, 163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n112 G hs' blocked
  · exact min_gate_1438207_n115 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n110
    (hs : St [6945541, 5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 4
    [13891081, 67108351, 92045311] [3, 7, 5, 4481, 409, 2999, 43, 3061, 163, 31, 29, 3407, 71, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n111 G hs' blocked
  · exact min_gate_1438207_n116 G hs' blocked
  · exact min_gate_1438207_n118 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n109
    (hs : St [5598283, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 4
    [6945541, 67108351] [3, 7, 5, 4481, 409, 2999, 43, 3061, 163, 31, 29, 3407, 71, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n110 G hs' blocked
  · exact min_gate_1438207_n119 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n108
    (hs : St [33554167, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 1
    [] [3, 5, 3061, 31, 29, 4481, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n107
    (hs : St [108163063, 13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n106
    (hs : St [92045311, 13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n105
    (hs : St [111128671, 33554167, 13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n104
    (hs : St [108163063, 33554167, 13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n103
    (hs : St [92045311, 33554167, 13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n102
    (hs : St [33554167, 13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 2
    [92045311, 108163063, 111128671] [3, 3061, 31, 29, 4481, 17, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n103 G hs' blocked
  · exact min_gate_1438207_n104 G hs' blocked
  · exact min_gate_1438207_n105 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n101
    (hs : St [13520383, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 3
    [33554167, 92045311, 108163063] [3, 5, 7, 4481, 2999, 3061, 163, 31, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n102 G hs' blocked
  · exact min_gate_1438207_n106 G hs' blocked
  · exact min_gate_1438207_n107 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n100
    (hs : St [92045311, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n99
    (hs : St [89572543, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n98
    (hs : St [152450047, 92045311, 33554167, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n97
    (hs : St [92045311, 33554167, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n98 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n96
    (hs : St [89572543, 33554167, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n95
    (hs : St [33554167, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 2
    [89572543, 92045311] [3, 7, 5, 4481, 31, 29, 17, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n96 G hs' blocked
  · exact min_gate_1438207_n97 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n94
    (hs : St [152450047, 92045311, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n93
    (hs : St [92045311, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 7, 5, 11, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n94 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n92
    (hs : St [152450047, 89572543, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n91
    (hs : St [152450047, 92045311, 89572543, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n90
    (hs : St [92045311, 89572543, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 7, 11, 5, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n91 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n89
    (hs : St [89572543, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 1
    [92045311, 152450047] [7, 3, 5, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n90 G hs' blocked
  · exact min_gate_1438207_n92 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n88
    (hs : St [152450047, 92045311, 33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n87
    (hs : St [92045311, 33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 7, 5, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n88 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n86
    (hs : St [152450047, 89572543, 33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n85
    (hs : St [152450047, 92045311, 89572543, 33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n84
    (hs : St [92045311, 89572543, 33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 7, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n85 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n83
    (hs : St [89572543, 33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 1
    [92045311, 152450047] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n84 G hs' blocked
  · exact min_gate_1438207_n86 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n82
    (hs : St [33554167, 13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 2
    [89572543, 92045311] [3, 7, 5, 4481, 31, 17, 29, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n83 G hs' blocked
  · exact min_gate_1438207_n87 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n81
    (hs : St [13891081, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 3
    [33554167, 89572543, 92045311] [3, 5, 7, 4481, 11, 2999, 3061, 31, 29, 163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n82 G hs' blocked
  · exact min_gate_1438207_n89 G hs' blocked
  · exact min_gate_1438207_n93 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n80
    (hs : St [108163063, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n79
    (hs : St [152450047, 92045311, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n78
    (hs : St [152450047, 108163063, 92045311, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n77
    (hs : St [108163063, 92045311, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 11, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n78 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n76
    (hs : St [92045311, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 11, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n77 G hs' blocked
  · exact min_gate_1438207_n79 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n75
    (hs : St [152450047, 108163063, 33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n74
    (hs : St [108163063, 33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n75 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n73
    (hs : St [152450047, 92045311, 33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n72
    (hs : St [152450047, 108163063, 92045311, 33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n71
    (hs : St [108163063, 92045311, 33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 11, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n72 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n70
    (hs : St [92045311, 33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n71 G hs' blocked
  · exact min_gate_1438207_n73 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n69
    (hs : St [33554167, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 2
    [92045311, 108163063] [3, 7, 3061, 31, 29, 4481, 17, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n70 G hs' blocked
  · exact min_gate_1438207_n74 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n68
    (hs : St [152450047, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n67
    (hs : St [152450047, 108163063, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n66
    (hs : St [108163063, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 7, 5, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n67 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n65
    (hs : St [252495391, 152450047, 92045311, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n64
    (hs : St [152450047, 92045311, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n65 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n63
    (hs : St [252495391, 152450047, 108163063, 92045311, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n62
    (hs : St [152450047, 108163063, 92045311, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 7, 5, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n63 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n61
    (hs : St [108163063, 92045311, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 7, 5, 11, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n62 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n60
    (hs : St [92045311, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 11, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n61 G hs' blocked
  · exact min_gate_1438207_n64 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n59
    (hs : St [252495391, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n58
    (hs : St [252495391, 152450047, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n57
    (hs : St [152450047, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 7, 5, 11, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n58 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n56
    (hs : St [252495391, 152450047, 108163063, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n55
    (hs : St [152450047, 108163063, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 5, 7, 11, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n56 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n54
    (hs : St [108163063, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 7, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n55 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n53
    (hs : St [252495391, 152450047, 92045311, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n52
    (hs : St [152450047, 92045311, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 7, 409, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n53 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n51
    (hs : St [252495391, 152450047, 108163063, 92045311, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n50
    (hs : St [152450047, 108163063, 92045311, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 5, 11, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n51 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n49
    (hs : St [108163063, 92045311, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 7, 5, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n50 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n48
    (hs : St [92045311, 33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n49 G hs' blocked
  · exact min_gate_1438207_n52 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n47
    (hs : St [33554167, 13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 3
    [92045311, 108163063, 152450047, 252495391] [3, 7, 5, 4481, 11, 29, 17, 31, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n48 G hs' blocked
  · exact min_gate_1438207_n54 G hs' blocked
  · exact min_gate_1438207_n57 G hs' blocked
  · exact min_gate_1438207_n59 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n46
    (hs : St [13891081, 13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 4
    [33554167, 92045311, 108163063, 152450047] [3, 7, 5, 11, 4481, 2999, 229, 163, 31, 29, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n47 G hs' blocked
  · exact min_gate_1438207_n60 G hs' blocked
  · exact min_gate_1438207_n66 G hs' blocked
  · exact min_gate_1438207_n68 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n45
    (hs : St [13520383, 6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 3
    [13891081, 33554167, 92045311, 108163063] [3, 5, 7, 4481, 2999, 3061, 31, 163, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n46 G hs' blocked
  · exact min_gate_1438207_n69 G hs' blocked
  · exact min_gate_1438207_n76 G hs' blocked
  · exact min_gate_1438207_n80 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n44
    (hs : St [6945541, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 4
    [13520383, 13891081, 33554167, 89572543, 92045311] [3, 7, 5, 4481, 2999, 3061, 163, 47, 31, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n45 G hs' blocked
  · exact min_gate_1438207_n81 G hs' blocked
  · exact min_gate_1438207_n95 G hs' blocked
  · exact min_gate_1438207_n99 G hs' blocked
  · exact min_gate_1438207_n100 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n43
    (hs : St [111128671, 33554167, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n42
    (hs : St [152450047, 92045311, 33554167, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n41
    (hs : St [111128671, 92045311, 33554167, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 111128672)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 111128672 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n40
    (hs : St [92045311, 33554167, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [111128671, 152450047] [3, 5, 7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n41 G hs' blocked
  · exact min_gate_1438207_n42 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n39
    (hs : St [33554167, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 2
    [92045311, 111128671] [3, 3061, 29, 4481, 17, 7, 43, 31, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n40 G hs' blocked
  · exact min_gate_1438207_n43 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n38
    (hs : St [252495391, 152450047, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n37
    (hs : St [152450047, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 5, 7, 409, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n38 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n36
    (hs : St [252495391, 152450047, 92045311, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n35
    (hs : St [152450047, 92045311, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 5, 7, 409, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n36 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n34
    (hs : St [92045311, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 229, 7, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n35 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n33
    (hs : St [252495391, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n32
    (hs : St [252495391, 152450047, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n31
    (hs : St [152450047, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 5, 11, 7, 409, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n32 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n30
    (hs : St [252495391, 92045311, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n29
    (hs : St [252495391, 152450047, 92045311, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 7, 2053, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n28
    (hs : St [152450047, 92045311, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 5, 7, 409, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n29 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n27
    (hs : St [92045311, 33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391] [3, 5, 7, 11, 11423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n28 G hs' blocked
  · exact min_gate_1438207_n30 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n26
    (hs : St [33554167, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 3
    [92045311, 152450047, 252495391] [3, 7, 5, 4481, 11423, 11, 43, 31, 17, 29, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n27 G hs' blocked
  · exact min_gate_1438207_n31 G hs' blocked
  · exact min_gate_1438207_n33 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n25
    (hs : St [252495391, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 7, 5, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n24
    (hs : St [252495391, 152450047, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 7, 2053, 5, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n23
    (hs : St [152450047, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391] [3, 11, 5, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n24 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n22
    (hs : St [252495391, 92045311, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 4723, 7, 5, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n21
    (hs : St [605468713, 152450047, 92045311, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n20
    (hs : St [252495391, 152450047, 92045311, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 7, 2053, 5, 409, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n19
    (hs : St [152450047, 92045311, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391, 605468713] [3, 7, 5, 11, 4723, 233, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n20 G hs' blocked
  · exact min_gate_1438207_n21 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n18
    (hs : St [92045311, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391] [3, 7, 5, 11, 229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n19 G hs' blocked
  · exact min_gate_1438207_n22 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n17
    (hs : St [252495391, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 4723, 7, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n16
    (hs : St [605468713, 152450047, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n15
    (hs : St [252495391, 152450047, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 7, 2053, 409, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n14
    (hs : St [152450047, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391, 605468713] [3, 5, 7, 4723, 233, 409, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n15 G hs' blocked
  · exact min_gate_1438207_n16 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n13
    (hs : St [605468713, 92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n12
    (hs : St [252495391, 92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [] [3, 5, 7, 2053, 4723]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n11
    (hs : St [605468713, 152450047, 92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n10
    (hs : St [605468713, 252495391, 152450047, 92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n9
    (hs : St [252495391, 152450047, 92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 2
    [605468713] [3, 7, 5, 4723, 269, 2053, 233, 11, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_1438207_n10 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n8
    (hs : St [152450047, 92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391, 605468713] [3, 5, 11, 7, 4723, 233, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n9 G hs' blocked
  · exact min_gate_1438207_n11 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n7
    (hs : St [92045311, 33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 3
    [152450047, 252495391, 605468713] [3, 7, 5, 11, 4723, 269, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n8 G hs' blocked
  · exact min_gate_1438207_n12 G hs' blocked
  · exact min_gate_1438207_n13 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n6
    (hs : St [33554167, 13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33554168)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33554168 4
    [92045311, 152450047, 252495391] [3, 7, 5, 4481, 4723, 11, 43, 31, 17, 29, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_1438207_n7 G hs' blocked
  · exact min_gate_1438207_n14 G hs' blocked
  · exact min_gate_1438207_n17 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n5
    (hs : St [13891081, 6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13891082)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13891082 5
    [33554167, 92045311, 152450047, 252495391] [3, 7, 5, 11, 4481, 4723, 2999, 43, 229, 163, 31, 29, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n6 G hs' blocked
  · exact min_gate_1438207_n18 G hs' blocked
  · exact min_gate_1438207_n23 G hs' blocked
  · exact min_gate_1438207_n25 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n4
    (hs : St [6945541, 5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 6945542)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6945542 5
    [13891081, 33554167, 92045311, 152450047] [3, 7, 5, 4481, 11423, 2999, 11, 43, 229, 3061, 163, 31, 47, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n5 G hs' blocked
  · exact min_gate_1438207_n26 G hs' blocked
  · exact min_gate_1438207_n34 G hs' blocked
  · exact min_gate_1438207_n37 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n3
    (hs : St [5598283, 4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 5598284 4
    [6945541, 33554167] [3, 7, 5, 4481, 2999, 43, 3061, 163, 31, 29, 3407, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_1438207_n4 G hs' blocked
  · exact min_gate_1438207_n39 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n2
    (hs : St [4194271, 3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 4194272)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 4194272 4
    [5598283, 6945541, 13520383, 33554167] [3, 7, 5, 4481, 2999, 3061, 47, 163, 31, 29, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n3 G hs' blocked
  · exact min_gate_1438207_n44 G hs' blocked
  · exact min_gate_1438207_n101 G hs' blocked
  · exact min_gate_1438207_n108 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_1438207_n1
    (hs : St [3472771, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3472772)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 3472772 4
    [4194271, 5598283, 6945541, 13520383] [3, 7, 5, 409, 2999, 3061, 47, 163, 31, 3407, 71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n2 G hs' blocked
  · exact min_gate_1438207_n109 G hs' blocked
  · exact min_gate_1438207_n120 G hs' blocked
  · exact min_gate_1438207_n127 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem min_gate_1438207
    (hs : St [131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3)
    (blocked : ∀ p ∈ ([1438207, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 962175 5
    [3472771, 4194271, 5598283, 13520383] [3, 7, 5, 409, 2999, 29, 71, 47, 163, 233, 3407, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_1438207_n1 G hs' blocked
  · exact min_gate_1438207_n128 G hs' blocked
  · exact min_gate_1438207_n140 G hs' blocked
  · exact min_gate_1438207_n142 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n149
    (hs : St [152450047, 92045311, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n148
    (hs : St [92045311, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 1381, 1103, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n149 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n147
    (hs : St [152450047, 89572543, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n146
    (hs : St [152450047, 92045311, 89572543, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n145
    (hs : St [92045311, 89572543, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 1381, 1103, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n146 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n144
    (hs : St [89572543, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 1
    [92045311, 152450047] [3, 7, 19, 1381, 1103, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n145 G hs' blocked
  · exact min_gate_4194271_n147 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n143
    (hs : St [152450047, 92045311, 67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n142
    (hs : St [92045311, 67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 1381, 11, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n143 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n141
    (hs : St [152450047, 89572543, 67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n140
    (hs : St [152450047, 92045311, 89572543, 67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n139
    (hs : St [92045311, 89572543, 67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 1381, 11, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n140 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n138
    (hs : St [89572543, 67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 1
    [92045311, 152450047] [3, 7, 19, 1381, 5, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n139 G hs' blocked
  · exact min_gate_4194271_n141 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n137
    (hs : St [67108351, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 1
    [89572543, 92045311] [3, 19, 1381, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n138 G hs' blocked
  · exact min_gate_4194271_n142 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n136
    (hs : St [152450047, 92045311, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n135
    (hs : St [92045311, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 1103, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n136 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n134
    (hs : St [152450047, 89572543, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n133
    (hs : St [152450047, 92045311, 89572543, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n132
    (hs : St [92045311, 89572543, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 1103, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n133 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n131
    (hs : St [89572543, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 1
    [92045311, 152450047] [3, 7, 1103, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n132 G hs' blocked
  · exact min_gate_4194271_n134 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n130
    (hs : St [152450047, 92045311, 67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n129
    (hs : St [92045311, 67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 7, 11, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n130 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n128
    (hs : St [152450047, 89572543, 67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n127
    (hs : St [152450047, 92045311, 89572543, 67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n126
    (hs : St [92045311, 89572543, 67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [152450047] [3, 5, 11, 31, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n127 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n125
    (hs : St [89572543, 67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 89572544)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 89572544 1
    [92045311, 152450047] [3, 7, 5, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n126 G hs' blocked
  · exact min_gate_4194271_n128 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n124
    (hs : St [67108351, 33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 1
    [89572543, 92045311] [3, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n125 G hs' blocked
  · exact min_gate_4194271_n129 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n123
    (hs : St [33548287, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 2
    [67108351, 89572543, 92045311] [3, 5, 29, 4481, 7, 1103, 31, 397, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n124 G hs' blocked
  · exact min_gate_4194271_n131 G hs' blocked
  · exact min_gate_4194271_n135 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n122
    (hs : St [152450047, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n121
    (hs : St [152450047, 108163063, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n120
    (hs : St [108163063, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 1381, 1103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n121 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n119
    (hs : St [152450047, 92045311, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n118
    (hs : St [152450047, 108163063, 92045311, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n117
    (hs : St [108163063, 92045311, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 1381, 1103, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n118 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n116
    (hs : St [92045311, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 1381, 1103, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n117 G hs' blocked
  · exact min_gate_4194271_n119 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n115
    (hs : St [152450047, 108163063, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n114
    (hs : St [108163063, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 1381, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n115 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n113
    (hs : St [152450047, 92045311, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n112
    (hs : St [304899883, 152450047, 108163063, 92045311, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n111
    (hs : St [252495391, 152450047, 108163063, 92045311, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n110
    (hs : St [152450047, 108163063, 92045311, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 47, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n111 G hs' blocked
  · exact min_gate_4194271_n112 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n109
    (hs : St [108163063, 92045311, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 1381, 31, 7, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n110 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n108
    (hs : St [92045311, 67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 1381, 11, 31, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n109 G hs' blocked
  · exact min_gate_4194271_n113 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n107
    (hs : St [67108351, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 1
    [92045311, 108163063] [3, 19, 1381, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n108 G hs' blocked
  · exact min_gate_4194271_n114 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n106
    (hs : St [152450047, 108163063, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n105
    (hs : St [108163063, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 1103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n106 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n104
    (hs : St [304899883, 152450047, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n103
    (hs : St [252495391, 152450047, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n102
    (hs : St [152450047, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n103 G hs' blocked
  · exact min_gate_4194271_n104 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n101
    (hs : St [304899883, 152450047, 108163063, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n100
    (hs : St [252495391, 152450047, 108163063, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n99
    (hs : St [152450047, 108163063, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n100 G hs' blocked
  · exact min_gate_4194271_n101 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n98
    (hs : St [108163063, 92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 1103, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n99 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n97
    (hs : St [92045311, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 1103, 11, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n98 G hs' blocked
  · exact min_gate_4194271_n102 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n96
    (hs : St [252495391, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n95
    (hs : St [152450047, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n94
    (hs : St [304899883, 152450047, 108163063, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n93
    (hs : St [252495391, 152450047, 108163063, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n92
    (hs : St [152450047, 108163063, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 5, 11, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n93 G hs' blocked
  · exact min_gate_4194271_n94 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n91
    (hs : St [108163063, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 7, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n92 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n90
    (hs : St [304899883, 152450047, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n89
    (hs : St [252495391, 152450047, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n88
    (hs : St [152450047, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n89 G hs' blocked
  · exact min_gate_4194271_n90 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n87
    (hs : St [304899883, 152450047, 108163063, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n86
    (hs : St [252495391, 152450047, 108163063, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n85
    (hs : St [152450047, 108163063, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 5, 11, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n86 G hs' blocked
  · exact min_gate_4194271_n87 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n84
    (hs : St [108163063, 92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 108163064)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 108163064 1
    [152450047] [3, 5, 31, 11, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n85 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n83
    (hs : St [92045311, 67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 1
    [108163063, 152450047] [3, 7, 11, 31, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n84 G hs' blocked
  · exact min_gate_4194271_n88 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n82
    (hs : St [67108351, 33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 2
    [92045311, 108163063, 152450047, 252495391] [3, 7, 5, 31, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n83 G hs' blocked
  · exact min_gate_4194271_n91 G hs' blocked
  · exact min_gate_4194271_n95 G hs' blocked
  · exact min_gate_4194271_n96 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n81
    (hs : St [33548287, 13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 2
    [67108351, 92045311, 108163063] [3, 29, 4481, 7, 1103, 5, 31, 397, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n82 G hs' blocked
  · exact min_gate_4194271_n97 G hs' blocked
  · exact min_gate_4194271_n105 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n80
    (hs : St [13520383, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 13520384)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 13520384 4
    [33548287, 67108351, 92045311, 108163063, 152450047] [3, 5, 7, 29, 4481, 19, 409, 2999, 1103, 61, 1381, 3061, 31, 3407, 71, 163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n81 G hs' blocked
  · exact min_gate_4194271_n107 G hs' blocked
  · exact min_gate_4194271_n116 G hs' blocked
  · exact min_gate_4194271_n120 G hs' blocked
  · exact min_gate_4194271_n122 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n79
    (hs : St [304899883, 152450047, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n78
    (hs : St [252495391, 152450047, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n77
    (hs : St [152450047, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 47, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n78 G hs' blocked
  · exact min_gate_4194271_n79 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n76
    (hs : St [368113831, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 368113832)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 368113832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n75
    (hs : St [304899883, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n74
    (hs : St [252495391, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n73
    (hs : St [304899883, 152450047, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n72
    (hs : St [368113831, 252495391, 152450047, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 368113832)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 368113832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n71
    (hs : St [304899883, 252495391, 152450047, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n70
    (hs : St [252495391, 152450047, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883, 368113831] [3, 11, 7, 4273, 2053, 5, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n71 G hs' blocked
  · exact min_gate_4194271_n72 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n69
    (hs : St [152450047, 92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 47, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n70 G hs' blocked
  · exact min_gate_4194271_n73 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n68
    (hs : St [92045311, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391, 304899883, 368113831] [3, 11, 5, 7, 47, 1103, 1381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n69 G hs' blocked
  · exact min_gate_4194271_n74 G hs' blocked
  · exact min_gate_4194271_n75 G hs' blocked
  · exact min_gate_4194271_n76 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n67
    (hs : St [252495391, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n66
    (hs : St [304899883, 152450047, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n65
    (hs : St [368113831, 252495391, 152450047, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 368113832)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 368113832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n64
    (hs : St [304899883, 252495391, 152450047, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n63
    (hs : St [252495391, 152450047, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883, 368113831] [3, 7, 2053, 5, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n64 G hs' blocked
  · exact min_gate_4194271_n65 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n62
    (hs : St [152450047, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 5, 11, 47, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n63 G hs' blocked
  · exact min_gate_4194271_n66 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n61
    (hs : St [368113831, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 368113832)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 368113832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n60
    (hs : St [304899883, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n59
    (hs : St [368113831, 252495391, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 368113832)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 368113832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n58
    (hs : St [304899883, 252495391, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n57
    (hs : St [252495391, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883, 368113831] [3, 7, 5, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n58 G hs' blocked
  · exact min_gate_4194271_n59 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n56
    (hs : St [304899883, 152450047, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n55
    (hs : St [368113831, 252495391, 152450047, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 368113832)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 368113832 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n54
    (hs : St [304899883, 252495391, 152450047, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n53
    (hs : St [252495391, 152450047, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883, 368113831] [3, 7, 2053, 5, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n54 G hs' blocked
  · exact min_gate_4194271_n55 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n52
    (hs : St [152450047, 92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 11, 5, 47, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n53 G hs' blocked
  · exact min_gate_4194271_n56 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n51
    (hs : St [92045311, 67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391, 304899883, 368113831] [3, 5, 7, 11, 47, 1381, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n52 G hs' blocked
  · exact min_gate_4194271_n57 G hs' blocked
  · exact min_gate_4194271_n60 G hs' blocked
  · exact min_gate_4194271_n61 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n50
    (hs : St [67108351, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 2
    [92045311, 152450047, 252495391] [3, 7, 5, 47, 19, 1381, 31, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n51 G hs' blocked
  · exact min_gate_4194271_n62 G hs' blocked
  · exact min_gate_4194271_n67 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n49
    (hs : St [304899883, 252495391, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n48
    (hs : St [252495391, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 11, 7, 4273, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n49 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n47
    (hs : St [304899883, 152450047, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n46
    (hs : St [304899883, 252495391, 152450047, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n45
    (hs : St [252495391, 152450047, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 11, 7, 4273, 2053, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n46 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n44
    (hs : St [152450047, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 5, 11, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n45 G hs' blocked
  · exact min_gate_4194271_n47 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n43
    (hs : St [304899883, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n42
    (hs : St [605468713, 304899883, 252495391, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n41
    (hs : St [304899883, 252495391, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [605468713] [3, 5, 7, 4273, 2053, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n42 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n40
    (hs : St [252495391, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 11, 7, 4273, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n41 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n39
    (hs : St [605468713, 152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n38
    (hs : St [605468713, 304899883, 152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n37
    (hs : St [304899883, 152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [605468713] [3, 5, 7, 4273, 409, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n38 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n36
    (hs : St [605468713, 304899883, 252495391, 152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n35
    (hs : St [304899883, 252495391, 152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [605468713] [3, 5, 7, 4273, 2053, 409, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n36 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n34
    (hs : St [252495391, 152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 11, 7, 4273, 2053, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n35 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n33
    (hs : St [152450047, 92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391, 304899883, 605468713] [3, 5, 11, 7, 4273, 233, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n34 G hs' blocked
  · exact min_gate_4194271_n37 G hs' blocked
  · exact min_gate_4194271_n39 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n32
    (hs : St [92045311, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391, 304899883] [3, 5, 11, 7, 1103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n33 G hs' blocked
  · exact min_gate_4194271_n40 G hs' blocked
  · exact min_gate_4194271_n43 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n31
    (hs : St [304899883, 252495391, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n30
    (hs : St [252495391, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 7, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n31 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n29
    (hs : St [605468713, 304899883, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n28
    (hs : St [536866807, 304899883, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n27
    (hs : St [304899883, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [536866807, 605468713] [3, 5, 7, 233, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n28 G hs' blocked
  · exact min_gate_4194271_n29 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n26
    (hs : St [605468713, 304899883, 252495391, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n25
    (hs : St [536866807, 304899883, 252495391, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n24
    (hs : St [304899883, 252495391, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [536866807, 605468713] [3, 5, 7, 2053, 409, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n25 G hs' blocked
  · exact min_gate_4194271_n26 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n23
    (hs : St [252495391, 152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 7, 2053, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n24 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n22
    (hs : St [152450047, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 1
    [252495391, 304899883] [3, 5, 11, 7, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n23 G hs' blocked
  · exact min_gate_4194271_n27 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n21
    (hs : St [605468713, 304899883, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n20
    (hs : St [536866807, 304899883, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n19
    (hs : St [304899883, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [536866807, 605468713] [3, 5, 233, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n20 G hs' blocked
  · exact min_gate_4194271_n21 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n18
    (hs : St [605468713, 304899883, 252495391, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n17
    (hs : St [536866807, 304899883, 252495391, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n16
    (hs : St [304899883, 252495391, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [536866807, 605468713] [3, 5, 7, 2053, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n17 G hs' blocked
  · exact min_gate_4194271_n18 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n15
    (hs : St [252495391, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 7, 2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n16 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n14
    (hs : St [605468713, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n13
    (hs : St [536866807, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n12
    (hs : St [605468713, 304899883, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n11
    (hs : St [536866807, 304899883, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n10
    (hs : St [304899883, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [536866807, 605468713] [3, 5, 7, 409, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n11 G hs' blocked
  · exact min_gate_4194271_n12 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n9
    (hs : St [605468713, 304899883, 252495391, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 605468714)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 605468714 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n8
    (hs : St [536866807, 304899883, 252495391, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 536866808)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 536866808 0
    [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n7
    (hs : St [304899883, 252495391, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 304899884)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 304899884 1
    [536866807, 605468713] [3, 5, 7, 2053, 409, 233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact min_gate_4194271_n8 G hs' blocked
  · exact min_gate_4194271_n9 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n6
    (hs : St [252495391, 152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 252495392)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 252495392 1
    [304899883] [3, 5, 7, 2053, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact min_gate_4194271_n7 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n5
    (hs : St [152450047, 92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 152450048)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 152450048 2
    [252495391, 304899883, 536866807, 605468713] [3, 5, 7, 11, 233, 409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n6 G hs' blocked
  · exact min_gate_4194271_n10 G hs' blocked
  · exact min_gate_4194271_n13 G hs' blocked
  · exact min_gate_4194271_n14 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n4
    (hs : St [92045311, 67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 92045312)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 92045312 2
    [152450047, 252495391, 304899883] [3, 5, 7, 11, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n5 G hs' blocked
  · exact min_gate_4194271_n15 G hs' blocked
  · exact min_gate_4194271_n19 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n3
    (hs : St [67108351, 33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 67108352)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 67108352 2
    [92045311, 152450047, 252495391] [3, 7, 5, 31, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact min_gate_4194271_n4 G hs' blocked
  · exact min_gate_4194271_n22 G hs' blocked
  · exact min_gate_4194271_n30 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n2
    (hs : St [33548287, 5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 33548288)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 33548288 3
    [67108351, 92045311, 152450047, 252495391] [3, 5, 7, 29, 4481, 1103, 11, 43, 31, 397, 3061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n3 G hs' blocked
  · exact min_gate_4194271_n32 G hs' blocked
  · exact min_gate_4194271_n44 G hs' blocked
  · exact min_gate_4194271_n48 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem min_gate_4194271_n1
    (hs : St [5598283, 1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 5598284)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 6046824 5
    [33548287, 67108351, 92045311, 152450047] [3, 5, 7, 29, 4481, 19, 409, 2999, 1103, 61, 1381, 43, 3061, 163, 47, 31, 3407, 71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n2 G hs' blocked
  · exact min_gate_4194271_n50 G hs' blocked
  · exact min_gate_4194271_n68 G hs' blocked
  · exact min_gate_4194271_n77 G hs' blocked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem min_gate_4194271
    (hs : St [1438207, 131071, 107773, 53887, 26407, 3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381] 3)
    (blocked : ∀ p ∈ ([4194271, 3472771, 53] : List ℕ), p ∉ P) : False := by
  obtain ⟨p, hp, hs'⟩ := G hs blocked 2906958 5
    [5598283, 13520383, 33548287, 67108351, 89572543, 92045311] [3, 5, 7, 29, 4481, 19, 409, 2999, 61, 71, 3061, 47, 163, 31, 3407]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_gate_4194271_n1 G hs' blocked
  · exact min_gate_4194271_n80 G hs' blocked
  · exact min_gate_4194271_n123 G hs' blocked
  · exact min_gate_4194271_n137 G hs' blocked
  · exact min_gate_4194271_n144 G hs' blocked
  · exact min_gate_4194271_n148 G hs' blocked

end
end OMA.GateMin

namespace OMA.GateContinuation

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- With binary exponent at least 64, five divisors occur and a sixth has two alternatives. -/
theorem forced_continuation {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (ha : padicValNat 2 n % 4 = 2)
    (hm : 64 ≤ padicValNat 2 n)
    (hcore : ∀ k ∈ ({7, 13, 127, 211, 421, 3301, 8191, 16381} : Finset ℕ), k ∣ n) :
    (∀ q ∈ ([26407, 53887, 107773, 131071, 1438207] : List ℕ), q ∣ n) ∧
    (3472771 ∣ n ∨ 4194271 ∣ n) := by
  obtain ⟨P, m, K, K', C, start, hPn⟩ :=
    OMA.Z53S.setup2 h (by decide : Nat.Prime 53) (by decide) hS he ha hm
  let X : List ℕ := [3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381]
  have memX : ∀ k ∈ X, k ∈ P := by
    intro k hk
    simp only [X, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact start.1 _ (by decide)
    · exact start.1 _ (by decide)
    all_goals exact (hPn _).mpr ⟨by norm_num, hcore _ (by decide), by decide, by decide⟩
  have h53 : 53 ∉ P := start.2.2.1 53 (by decide)
  let State (X : List ℕ) (prev : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ ∀ q ∈ P, q < prev → q ∈ X
  have G := fun {prev : ℕ} {X Y : List ℕ} =>
    OMA.GateMin.step C (prev := prev) (X := X) (Y := Y)
  have hs0 : State X 3 := by
    refine ⟨memX, by decide +kernel, ?_⟩
    intro p hp hlt
    obtain ⟨hprime, hodd⟩ := C.2.2.1 p hp
    have htwo := hprime.two_le
    omega
  have h26407 : 26407 ∈ P := by
    by_contra absent
    apply OMA.GateMin.min_gate_26407 (St := State) G hs0
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absent
    · exact h53
  let X1 := 26407 :: X
  have hs1 : State X1 3 :=
    ⟨List.forall_mem_cons.mpr ⟨h26407, hs0.1⟩, by decide +kernel,
      fun p hp hlt => List.mem_cons_of_mem _ (hs0.2.2 p hp hlt)⟩
  have h53887 : 53887 ∈ P := by
    by_contra absent
    apply OMA.GateMin.min_gate_53887 (St := State) G hs1
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absent
    · exact h53
  let X2 := 53887 :: X1
  have hs2 : State X2 3 :=
    ⟨List.forall_mem_cons.mpr ⟨h53887, hs1.1⟩, by decide +kernel,
      fun p hp hlt => List.mem_cons_of_mem _ (hs1.2.2 p hp hlt)⟩
  have h107773 : 107773 ∈ P := by
    by_contra absent
    apply OMA.GateMin.min_gate_107773 (St := State) G hs2
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absent
    · exact h53
  let X3 := 107773 :: X2
  have hs3 : State X3 3 :=
    ⟨List.forall_mem_cons.mpr ⟨h107773, hs2.1⟩, by decide +kernel,
      fun p hp hlt => List.mem_cons_of_mem _ (hs2.2.2 p hp hlt)⟩
  have h131071 : 131071 ∈ P := by
    by_contra absent
    apply OMA.GateMin.min_gate_131071 (St := State) G hs3
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absent
    · exact h53
  let X4 := 131071 :: X3
  have hs4 : State X4 3 :=
    ⟨List.forall_mem_cons.mpr ⟨h131071, hs3.1⟩, by decide +kernel,
      fun p hp hlt => List.mem_cons_of_mem _ (hs3.2.2 p hp hlt)⟩
  have h1438207 : 1438207 ∈ P := by
    by_contra absent
    apply OMA.GateMin.min_gate_1438207 (St := State) G hs4
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absent
    · exact h53
  let X5 := 1438207 :: X4
  have hs5 : State X5 3 :=
    ⟨List.forall_mem_cons.mpr ⟨h1438207, hs4.1⟩, by decide +kernel,
      fun p hp hlt => List.mem_cons_of_mem _ (hs4.2.2 p hp hlt)⟩
  have fork : 3472771 ∈ P ∨ 4194271 ∈ P := by
    by_cases first : 3472771 ∈ P
    · exact Or.inl first
    apply Or.inr
    by_contra second
    apply OMA.GateMin.min_gate_4194271 (St := State) G hs5
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact second
    · exact first
    · exact h53
  refine ⟨?_, fork.imp (fun hp => ((hPn _).mp hp).2.1) (fun hp => ((hPn _).mp hp).2.1)⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ((hPn _).mp h26407).2.1
  · exact ((hPn _).mp h53887).2.1
  · exact ((hPn _).mp h107773).2.1
  · exact ((hPn _).mp h131071).2.1
  · exact ((hPn _).mp h1438207).2.1

end OMA.GateContinuation

namespace OMA.ThreeSupplierGates

private theorem binary_exclusion {p k m : ℕ} (hk : Odd k)
    (hperiod : ((2 : ZMod p) ^ k) ^ 20 = 1)
    (h2 : ((2 : ZMod p) ^ k) ^ 2 ≠ -1)
    (h6 : ((2 : ZMod p) ^ k) ^ 6 ≠ -1)
    (h14 : ((2 : ZMod p) ^ k) ^ 14 ≠ -1)
    (h18 : ((2 : ZMod p) ^ k) ^ 18 ≠ -1)
    (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) : ¬ p ∣ 2 ^ m + 1 := by
  intro hd
  have hzero := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mpr hd
  push_cast at hzero
  have hneg : (2 : ZMod p) ^ m = -1 := by linear_combination hzero
  have hres : ((2 : ZMod p) ^ k) ^ (m % 20) = -1 := calc
    _ = ((2 : ZMod p) ^ k) ^ m := by
      conv_rhs => rw [← Nat.mod_add_div m 20, pow_add, pow_mul, hperiod, one_pow, mul_one]
    _ = ((2 : ZMod p) ^ m) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    _ = -1 := by rw [hneg, hk.neg_one_pow]
  have hmod := Nat.mod_mod_of_dvd m (by decide : 4 ∣ 20)
  rcases (show m % 20 = 2 ∨ m % 20 = 6 ∨ m % 20 = 14 ∨ m % 20 = 18 by omega) with
    hr | hr | hr | hr
  · exact h2 (hr ▸ hres)
  · exact h6 (hr ▸ hres)
  · exact h14 (hr ▸ hres)
  · exact h18 (hr ▸ hres)

private theorem repeated_exclusion {p d e : ℕ} (hd : Odd d)
    (hperiod : ((53 : ZMod p) ^ 4) ^ d = 1) (hdist : (-1 : ZMod p) ≠ 1)
    (he : e % 32 = 0) : ¬ p ∣ 1 + 53 ^ e := by
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff (1 + 53 ^ e) p).mpr h
  push_cast at hzero
  have hneg : (53 : ZMod p) ^ e = -1 := by linear_combination hzero
  have he4 : e = 4 * (e / 4) := by omega
  apply hdist
  calc
    (-1 : ZMod p) = ((53 : ZMod p) ^ e) ^ d := by rw [hneg, hd.neg_one_pow]
    _ = (((53 : ZMod p) ^ 4) ^ d) ^ (e / 4) := by
      conv_lhs => rw [he4, pow_mul, ← pow_mul, mul_comm, pow_mul]
    _ = 1 := by rw [hperiod, one_pow]

set_option maxRecDepth 4096 in
theorem gate_exclusions {p m e : ℕ} (hp : p ∈ ({421, 3301, 16381} : Finset ℕ))
    (hm20 : m % 20 ≠ 10) (hm4 : m % 4 = 2) (he : e % 32 = 0) :
    ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 53 ^ e := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · constructor
    · exact binary_exclusion (k := 21) ⟨10, rfl⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hm4 hm20
    · exact repeated_exclusion (d := 105) ⟨52, rfl⟩ (by decide +kernel) (by decide +kernel) he
  · constructor
    · exact binary_exclusion (k := 33) ⟨16, rfl⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hm4 hm20
    · exact repeated_exclusion (d := 825) ⟨412, rfl⟩ (by decide +kernel) (by decide +kernel) he
  · constructor
    · exact binary_exclusion (k := 819) ⟨409, rfl⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hm4 hm20
    · exact repeated_exclusion (d := 4095) ⟨2047, rfl⟩ (by decide +kernel) (by decide +kernel) he

end OMA.ThreeSupplierGates

namespace OMA.GateSupplier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Each simple prime missing from the two prime-power sources has a unique
simple odd supplier in the unitary-perfect balance. -/
theorem unique_supplier {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpn : p ∣ n)
    (ha : ¬ p ∣ 2 ^ padicValNat 2 n + 1)
    (he : ¬ p ∣ 53 ^ n.factorization 53 + 1) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∣ n ∧ p ∣ q + 1 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have mem {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hrn : r ∣ n) :
      r ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩⟩,
      by simpa using hr53⟩
  obtain ⟨h53n, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨show Nat.Prime 53 by decide, h53n, hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hd : p ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem _ (mem hp hp2 hp53 hpn)
  have hall := hd.mul_left (2 ^ (padicValNat 2 n + 1) * 53 ^ n.factorization 53)
  rw [← E] at hall
  have hroot : ¬ p ∣ (2 ^ padicValNat 2 n + 1) * (1 + 53 ^ n.factorization 53) := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact ha h
    · exact he (by simpa only [Nat.add_comm 1] using h)
  obtain ⟨q, hqP, hdq⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r + 1)).mp
    ((hp.dvd_mul.mp hall).resolve_left hroot)
  obtain ⟨hq, hq2⟩ := hP q hqP
  obtain ⟨hqerase, hout⟩ := Finset.mem_filter.mp hqP
  have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hqerase).2
  refine ⟨q, ⟨hq, hq2, by simpa using hout, hqn, hdq⟩, ?_⟩
  rintro x ⟨hx, hx2, hx53, hxn, hdx⟩
  obtain ⟨_, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (show Nat.Prime 53 by decide)) E
  exact unique p hp hp2 (by simpa using hp53) x (mem hx hx2 hx53 hxn) q hqP hdx hdq

end OMA.GateSupplier

namespace OMA.GateSupplier

/-- Primes that are three modulo four cannot divide either even power plus one.
The three additional primes are handled by the modular computations above. -/
theorem all_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (he : n.factorization 53 % 32 = 0) (h20 : padicValNat 2 n % 20 ≠ 10)
    (h4 : padicValNat 2 n % 4 = 2) :
    ∀ g : ℕ, g.Prime → g ∣ n → (g % 4 = 3 ∨ g ∈ ({421, 3301, 16381} : Finset ℕ)) →
      ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∣ n ∧ g ∣ q + 1 := by
  intro g hg hgn kind
  have gt : g ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ (2 % 4 = 3 ∨ 2 ∈ ({421, 3301, 16381} : Finset ℕ))) kind
  have gf : g ≠ 53 := by
    rintro rfl
    exact (by decide : ¬ (53 % 4 = 3 ∨ 53 ∈ ({421, 3301, 16381} : Finset ℕ))) kind
  apply unique_supplier hn hS hg gt gf hgn
  all_goals
    rcases kind with hmod | hgate
    · have exclude {b k : ℕ} (hk : Even k) : ¬ g ∣ b ^ k + 1 := by
        intro hd
        have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
          hg gt hk (by simpa only [Nat.add_comm 1] using hd : g ∣ 1 + b ^ k)
        omega
      apply exclude
      first
        | exact ⟨padicValNat 2 n / 2, by omega⟩
        | exact ⟨n.factorization 53 / 2, by omega⟩
    · obtain ⟨hb, hr⟩ := OMA.ThreeSupplierGates.gate_exclusions hgate h20 h4 he
      first | exact hb | simpa only [Nat.add_comm 1] using hr

end OMA.GateSupplier

namespace OMA.GateAbundance

open Finset

theorem partial_product_lt {P X : Finset ℕ} {m e : ℕ} (hX : X ⊆ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q) :
    (∏ q ∈ X, (q + 1)) < 2 * ∏ q ∈ X, q := by
  by_contra! hab
  rw [← Finset.prod_sdiff (f := fun q => q + 1) hX,
      ← Finset.prod_sdiff (f := fun q => q) hX] at E
  have hrem : (∏ q ∈ P \ X, q) ≤ ∏ q ∈ P \ X, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  let t := (∏ q ∈ P \ X, (q + 1)) * ∏ q ∈ X, (q + 1)
  have ht : 0 < t := Nat.mul_pos (Finset.prod_pos fun q _ => Nat.succ_pos q)
    (Finset.prod_pos fun q _ => Nat.succ_pos q)
  have hle : (∏ q ∈ P \ X, q) * (2 * ∏ q ∈ X, q) ≤ t := Nat.mul_le_mul hrem hab
  have hcoef : 2 ^ m * 53 ^ e < (2 ^ m + 1) * (1 + 53 ^ e) := by
    nlinarith [Nat.zero_le (2 ^ m), Nat.zero_le (53 ^ e)]
  apply (ne_of_lt ((Nat.mul_le_mul_left (2 ^ m * 53 ^ e) hle).trans_lt
    (Nat.mul_lt_mul_of_pos_right hcoef ht)))
  dsimp [t]
  rw [pow_succ] at E
  linear_combination -E

end OMA.GateAbundance

namespace OMA.GateGaps

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts five_dvd_two_pow_add_one prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxHeartbeats 1500000 in
/-- In each of the two branches, a further simple prime must meet
the threshold obtained from the exact abundance of the sixteen known primes. -/
theorem gap_after_fork {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (h4 : padicValNat 2 n % 4 = 2)
    (known : ∀ p ∈ ({7,13,127,211,421,3301,8191,16381} : Finset ℕ), p ∣ n)
    (extra : ∀ p ∈ ([26407,53887,107773,131071,1438207] : List ℕ), p ∣ n)
    {s L : ℕ} (branch : s = 3472771 ∧ L = 17841910 ∨ s = 4194271 ∧ L = 9471326)
    (hsn : s ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → q ∣ n →
      q ∉ (s :: [3,5,7,13,127,211,421,3301,8191,16381,26407,53887,107773,131071,1438207]) →
      L ≤ q := by
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({53} : Finset ℕ))
  have mem {r : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h53 : r ≠ 53) (hd : r ∣ n) : r ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩,
      by simpa using h53⟩
  obtain ⟨hd, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨pr, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨show Nat.Prime 53 by decide, hd, hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  obtain ⟨closed, root, _⟩ := facts pr (prime_dvd_prime_pow (show Nat.Prime 53 by decide)) balance
  have five : 5 ∈ P := root 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one h4)
  have three : 3 ∈ P := closed 3 (by decide) (by decide) (by decide) 5 five (by decide)
  let B := (s :: [3,5,7,13,127,211,421,3301,8191,16381,26407,53887,107773,131071,1438207]).toFinset
  have hB : B ⊆ P := by
    intro p hp
    simp only [B, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases branch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact mem (by norm_num1) (by decide) (by decide) hsn
    · exact three
    · exact five
    all_goals apply mem (by norm_num1) (by decide) (by decide)
    all_goals first | exact known _ (by decide) | exact extra _ (by decide)
  intro q hq hq2 hq53 hqn outside
  have hnot : q ∉ B := by simpa only [B, List.mem_toFinset] using outside
  have h := OMA.GateAbundance.partial_product_lt (X := insert q B)
    (Finset.insert_subset (mem hq hq2 hq53 hqn) hB) balance
  rw [Finset.prod_insert hnot, Finset.prod_insert hnot] at h
  rcases branch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (∏ r ∈ B, (r+1)) = 1369528128125136819594915546780126239100274700426674176 by decide,
        show (∏ r ∈ B, r) = 684764102442096994732191267297313720808543076039629445 by decide] at h
    omega
  · rw [show (∏ r ∈ B, (r+1)) = 1654060065275714575732586423820675138224907183168946176 by decide,
        show (∏ r ∈ B, r) = 827030119957208985041738311820264370178560226425471945 by decide] at h
    omega

end OMA.GateGaps

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1_H2_R1

/-- The prime 3472771 supplies 16381 through its successor 4 · 53 · 16381. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 64 ≤ padicValNat 2 n →
    (∀ k ∈ ({7, 13, 127, 211, 421, 3301, 8191, 16381} : Finset ℕ), k ∣ n) → ¬ 3391 ∣ n →
    (∀ k ∈ ([26407, 53887, 107773, 131071, 1438207] : List ℕ), k ∣ n) →
    (∀ g : ℕ, g.Prime → g ∣ n → (g % 4 = 3 ∨ g ∈ ({421, 3301, 16381} : Finset ℕ)) → ∃! q : ℕ,
      q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∣ n ∧ g ∣ q + 1) →
    3472771 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → q ∣ n →
      q ∉ (3472771 :: [3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381, 26407, 53887, 107773, 131071, 1438207] : List ℕ) → 17841910 ≤ q) →
    padicValNat 2 n ≤ A

/-- When 3472771 is absent, 4194271 supplies 131071 through its successor 32 · 131071. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 64 ≤ padicValNat 2 n →
    (∀ k ∈ ({7, 13, 127, 211, 421, 3301, 8191, 16381} : Finset ℕ), k ∣ n) → ¬ 3391 ∣ n →
    (∀ k ∈ ([26407, 53887, 107773, 131071, 1438207] : List ℕ), k ∣ n) →
    (∀ g : ℕ, g.Prime → g ∣ n → (g % 4 = 3 ∨ g ∈ ({421, 3301, 16381} : Finset ℕ)) → ∃! q : ℕ,
      q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∣ n ∧ g ∣ q + 1) →
    ¬ 3472771 ∣ n → 4194271 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → q ∣ n →
      q ∉ (4194271 :: [3, 5, 7, 13, 127, 211, 421, 3301, 8191, 16381, 26407, 53887, 107773, 131071, 1438207] : List ℕ) → 9471326 ≤ q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 63 (max A B), ?_⟩
  intro n hn hS he h20 h28 h4 _ h3391 hlisted
  by_cases h64 : 64 ≤ padicValNat 2 n
  · obtain ⟨K, hK, known⟩ := hlisted
    simp only [List.mem_singleton] at hK
    subst K
    obtain ⟨extra, hnext⟩ := OMA.GateContinuation.forced_continuation hn hS he h4 h64 known
    have hsuppliers := OMA.GateSupplier.all_sources hn hS he h20 h4
    by_cases hleft : 3472771 ∣ n
    · have h := hA n hn hS he h20 h28 h4 h64 known h3391 extra hsuppliers hleft
        (OMA.GateGaps.gap_after_fork hn hS h4 known extra (Or.inl ⟨rfl, rfl⟩) hleft)
      omega
    · have hright := hnext.resolve_left hleft
      have h := hB n hn hS he h20 h28 h4 h64 known h3391 extra hsuppliers hleft hright
        (OMA.GateGaps.gap_after_fork hn hS h4 known extra (Or.inr ⟨rfl, rfl⟩) hright)
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H2_R1_H2_R1
