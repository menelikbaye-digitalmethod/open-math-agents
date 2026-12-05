import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! The interval gap for least prime 191 and supplier 7873 or 18541. -/

namespace OMA.Erdos1052Interval191

open Finset
open scoped BigOperators

private abbrev num : ℕ := 257 * 8631514233
private abbrev den : ℕ := 2 ^ 41
-- Replacing 2^424 by 2^64 in the lower endpoint enlarges the interval.
private abbrev lowerNum : ℕ := num * 2 ^ 64
private abbrev lowerDen : ℕ := den * (2 ^ 64 + 1)

/-- The factor 3 is accounted for separately from the other odd prime factors. -/
private def slots (r : ℕ) : Finset ℕ := ((r + 1).primeFactors.erase 2).erase 3

private abbrev cost (r : ℕ) : ℕ := (r + 1).factorization 3

private def alpha (r : ℕ) : ℚ := ((r : ℚ) + 1) / r
private def mass (T : Finset ℕ) : ℚ := ∏ r ∈ T, alpha r

private structure State (q lo b : ℕ) (O T : Finset ℕ) : Prop where
  prime : ∀ r ∈ T, r.Prime
  floor : ∀ r ∈ T, lo ≤ r
  excluded : ∀ r ∈ T, r ≠ q ∧ r ≠ 257 ∧ r ≠ 331 ∧ r ≠ 661
  disjoint : Disjoint O T
  support : ∀ r ∈ T, slots r ⊆ O ∪ T
  square : ∀ r ∈ T, ∀ c ∈ slots r, ¬ c ^ 2 ∣ r + 1
  unique : ∀ r ∈ T, ∀ s ∈ T, ∀ c ∈ slots r, c ∈ slots s → r = s
  budget : ∑ r ∈ T, cost r ≤ b

/-- Enumerate each subset by its product and the complementary list. -/
private def partitions (hi : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => if hi = 0 then [] else [(1, [])]
  | c :: cs =>
    if hi = 0 then []
    else (partitions hi cs).map (fun (d, rest) => (d, c :: rest)) ++
      (partitions (hi / c) cs).map (fun (d, rest) => (c * d, rest))

/-- Enumerate the terms of a doubling progression in `(lo, hi]`. -/
private def doubles (lo hi : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if hi < n then []
    else if lo < n then n :: doubles lo hi fuel (2 * n)
    else doubles lo hi fuel (2 * n)

-- The doubling enumeration and modular repeated squaring are adapted from the merged proof
-- of the adjacent H1, the bound for the least remaining prime in the third residual equation for 47.
-- Source: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H1.
private def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let r := modPow m a fuel (e / 2)
      (r * r * (if e % 2 = 0 then 1 else a)) % m

/-- Small divisors and Fermat tests eliminate composite candidates. -/
private def possible (q r : ℕ) : Bool :=
  r != q && r != 257 && r != 331 && r != 661 &&
  r % 3 != 0 && r % 5 != 0 && r % 7 != 0 && r % 11 != 0 && r % 13 != 0 &&
  r % 17 != 0 && r % 19 != 0 &&
  modPow r 2 64 (r - 1) == 1 && modPow r 3 64 (r - 1) == 1 && modPow r 5 64 (r - 1) == 1

private def allowance (size b : ℕ) : ℕ := 2 * (size + b) + 4

private def cutoff (size b A B : ℕ) : ℕ :=
  allowance size b * (lowerNum * B) / (lowerNum * B - lowerDen * A) + 2

private structure Frame where
  available : List ℕ
  threes : ℕ
  floor : ℕ
  top : ℕ
  bottom : ℕ
  deriving DecidableEq

private def successors (q : ℕ) (f : Frame) (hi : ℕ) : List Frame :=
  (partitions (hi / 2) f.available).flatMap fun (d, rest) =>
    (List.range (f.threes + 1)).flatMap fun j =>
      (doubles f.floor hi 64 (2 * (3 ^ j * d))).filterMap fun n =>
        if possible q (n - 1) then
          some ⟨(n - 1) :: rest, f.threes - j, n, f.top * n, f.bottom * (n - 1)⟩
        else none

/-- A node closes above the interval or when all completions are below it. Otherwise its
least remaining prime is below `cutoff`, and is among the enumerated successors. -/
private def next (q : ℕ) (f : Frame) : Option (List Frame) :=
  if num * f.bottom ≤ den * f.top then some []
  else if lowerNum * f.bottom ≤ lowerDen * f.top then none
  else
    let hi := cutoff f.available.length f.threes f.top f.bottom
    if hi ≤ f.floor then some []
    else if 2 ^ 64 ≤ hi then none
    else some (successors q f hi)

private def search (q : ℕ) : ℕ → Frame → Bool
  | 0, _ => false
  | fuel + 1, f =>
    match next q f with
    | none => false
    | some fs => fs.all (search q fuel)

private def frontier (q : ℕ) : ℕ → Frame → List Frame
  | 0, f => [f]
  | fuel + 1, f =>
    match next q f with
    | none => [f]
    | some fs => fs.flatMap (frontier q fuel)

private def initial (q : ℕ) (O : List ℕ) : Frame := ⟨O, 1, 192, 192 * (q + 1), 191 * q⟩

private def first7873 : Frame := initial 7873 [191, 7873, 47, 71, 73]
private def first18541 : Frame := initial 18541 [191, 18541, 31, 47, 71]

private theorem mem_slots {r c : ℕ} : c ∈ slots r ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ r + 1 := by
  simp only [slots, mem_erase, Nat.mem_primeFactors]
  tauto

private theorem factor_lt {r c : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hc : c ∈ slots r) :
    2 * c ≤ r + 1 := by
  obtain ⟨prime, ne2, _, dvd⟩ := mem_slots.mp hc
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le prime ne2 hr (by omega) dvd

-- The squarefree factorization argument is adapted from the adjacent merged H1 proof
-- for the least remaining prime in the third residual equation for 47.
private theorem shape {r : ℕ} (square : ∀ c ∈ slots r, ¬ c ^ 2 ∣ r + 1) :
    r + 1 = 2 ^ (r + 1).factorization 2 * (3 ^ cost r * ∏ c ∈ slots r, c) := by
  let f := fun c : ℕ => c ^ (r + 1).factorization c
  have sub : (r + 1).primeFactors ⊆ insert 2 (insert 3 (slots r)) := by
    intro c hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h3 : c = 3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, hc⟩⟩))
  have enlarge : ∏ c ∈ (r + 1).primeFactors, f c = ∏ c ∈ insert 2 (insert 3 (slots r)), f c := by
    apply prod_subset sub
    intro c _ hc
    have zero : (r + 1).factorization c = 0 := Finsupp.notMem_support_iff.mp hc
    simp [f, zero]
  have one : ∏ c ∈ slots r, f c = ∏ c ∈ slots r, c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨cp, _, _, cd⟩ := mem_slots.mp hc
    have positive := cp.factorization_pos_of_dvd (Nat.add_one_ne_zero _) cd
    have less : (r + 1).factorization c < 2 := by
      by_contra! h
      exact square c hc ((cp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero _)).mpr h)
    simp [f, show (r + 1).factorization c = 1 by omega]
  calc
    r + 1 = ∏ c ∈ (r + 1).primeFactors, f c := Nat.prod_primeFactors_pow_factorization (Nat.add_one_ne_zero _)
    _ = ∏ c ∈ insert 2 (insert 3 (slots r)), f c := enlarge
    _ = _ := by
      rw [prod_insert (by simp [slots]), prod_insert (by simp [slots]), one]

private theorem least_support {q lo b r : ℕ} {O T : Finset ℕ}
    (st : State q lo b O T) (hr : r ∈ T) (least : ∀ s ∈ T, r ≤ s) (hr3 : 3 ≤ r) :
    slots r ⊆ O := by
  intro c hc
  rcases mem_union.mp (st.support r hr hc) with old | new
  · exact old
  · have := factor_lt (st.prime r hr) hr3 hc
    have := least c new
    omega

private theorem cost_le {q lo b r : ℕ} {O T : Finset ℕ} (st : State q lo b O T) (hr : r ∈ T) :
    cost r ≤ b :=
  (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr).trans st.budget

private theorem advance {q lo b r : ℕ} {O T : Finset ℕ} (st : State q lo b O T) (hr : r ∈ T)
    (least : ∀ s ∈ T, r ≤ s) : State q (r + 1) (b - cost r) (insert r (O \ slots r)) (T.erase r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => st.prime s (mem_of_mem_erase hs)
  · intro s hs
    have := least s (mem_of_mem_erase hs)
    have := (mem_erase.mp hs).1
    omega
  · exact fun s hs => st.excluded s (mem_of_mem_erase hs)
  · refine disjoint_left.mpr ?_
    intro c hc ht
    rcases mem_insert.mp hc with rfl | old
    · exact (mem_erase.mp ht).1 rfl
    · exact disjoint_left.mp st.disjoint (mem_sdiff.mp old).1 (mem_of_mem_erase ht)
  · intro s hs c hc
    have hsT := mem_of_mem_erase hs
    have unused : c ∉ slots r := fun hit => (mem_erase.mp hs).1 (st.unique s hsT r hr c hc hit)
    rcases mem_union.mp (st.support s hsT hc) with old | new
    · exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old, unused⟩))
    · by_cases h : c = r
      · exact mem_union_left _ (mem_insert.mpr (Or.inl h))
      · exact mem_union_right _ (mem_erase.mpr ⟨h, new⟩)
  · exact fun s hs => st.square s (mem_of_mem_erase hs)
  · exact fun s hs t ht => st.unique s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)
  · have bound := st.budget
    rw [← add_sum_erase T cost hr] at bound
    omega

private theorem partitions_complete {O : List ℕ} (nd : O.Nodup) {U : Finset ℕ} {hi : ℕ}
    (sub : U ⊆ O.toFinset) (pos : ∀ c ∈ U, 0 < c) (bound : ∏ c ∈ U, c ≤ hi) :
    ∃ rest : List ℕ, (∏ c ∈ U, c, rest) ∈ partitions hi O ∧ rest.Nodup ∧ rest.toFinset = O.toFinset \ U := by
  have hi0 : hi ≠ 0 := (lt_of_lt_of_le (prod_pos pos) bound).ne'
  induction O generalizing U hi with
  | nil =>
    have : U = ∅ := by simpa using sub
    subst U
    exact ⟨[], by simp [partitions, hi0], by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨notmem, ndcs⟩ := List.nodup_cons.mp nd
    have ncs : c ∉ cs.toFinset := by simpa using notmem
    rw [List.toFinset_cons] at sub ⊢
    by_cases hc : c ∈ U
    · have hsub : U.erase c ⊆ cs.toFinset := by
        intro x hx
        obtain ⟨hne, hm⟩ := mem_erase.mp hx
        exact (mem_insert.mp (sub hm)).resolve_left hne
      have boundRest : ∏ x ∈ U.erase c, x ≤ hi / c := by
        apply (Nat.le_div_iff_mul_le (pos c hc)).mpr
        rw [mul_comm, mul_prod_erase U (fun x => x) hc]
        exact bound
      have posRest : ∀ x ∈ U.erase c, 0 < x := fun x hx => pos x (mem_of_mem_erase hx)
      obtain ⟨rest, hm, hn, he⟩ := ih ndcs hsub posRest boundRest
        (lt_of_lt_of_le (prod_pos posRest) boundRest).ne'
      refine ⟨rest, ?_, hn, ?_⟩
      · rw [← mul_prod_erase U (fun x => x) hc, partitions, if_neg hi0]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
      · rw [he]
        ext x
        by_cases hx : x = c
        · subst x
          simp [hc, ncs]
        · simp [hx]
    · have hsub : U ⊆ cs.toFinset := by
        intro x hx
        exact (mem_insert.mp (sub hx)).resolve_left (fun e => hc (e ▸ hx))
      obtain ⟨rest, hm, hn, he⟩ := ih ndcs hsub pos bound hi0
      refine ⟨c :: rest, ?_, ?_, ?_⟩
      · rw [partitions, if_neg hi0]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
      · apply List.nodup_cons.mpr ⟨?_, hn⟩
        intro bad
        have : c ∈ rest.toFinset := List.mem_toFinset.mpr bad
        rw [he] at this
        exact ncs (mem_sdiff.mp this).1
      · rw [List.toFinset_cons, he]
        ext x
        by_cases hx : x = c
        · subst x
          simp [hc]
        · simp [hx]

private theorem doubles_complete {lo hi n e fuel : ℕ} (he : e < fuel)
    (hlo : lo < n * 2 ^ e) (hhi : n * 2 ^ e ≤ hi) : n * 2 ^ e ∈ doubles lo hi fuel n := by
  induction fuel generalizing n e with
  | zero => omega
  | succ fuel ih =>
    have hpow : 1 ≤ (2 : ℕ) ^ e := Nat.succ_le_of_lt (by positivity)
    have hnhi : n ≤ hi := (Nat.le_mul_of_pos_right _ hpow).trans hhi
    rw [doubles, if_neg (not_lt.mpr hnhi)]
    cases e with
    | zero =>
      simp only [pow_zero, mul_one] at hlo ⊢
      simp [hlo]
    | succ e =>
      have eq : n * 2 ^ (e + 1) = (2 * n) * 2 ^ e := by rw [pow_succ]; ac_rfl
      rw [eq] at hlo hhi ⊢
      have hm := ih (by omega) hlo hhi
      by_cases h : lo < n
      · simp [h, hm]
      · simpa [h] using hm

private theorem modPow_lt {m a fuel e : ℕ} (hm : 0 < m) : modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    rw [modPow]
    split <;> exact Nat.mod_lt _ hm

private theorem modPow_modEq {m a fuel e : ℕ} (he : e < 2 ^ fuel) :
    modPow m a fuel e ≡ a ^ e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, modPow, Nat.ModEq]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [hz, modPow, Nat.ModEq]
    have ht : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    have hm := ih ht
    have bit : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
      split
      · rename_i h; simp [h]
      · have : e % 2 = 1 := by omega
        simp [this]
    rw [modPow, if_neg hz, bit]
    calc
      _ ≡ modPow m a fuel (e / 2) * modPow m a fuel (e / 2) * a ^ (e % 2) [MOD m] := by
        simp [Nat.ModEq]
      _ ≡ a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) [MOD m] := (hm.mul hm).mul (Nat.ModEq.refl _)
      _ ≡ a ^ e [MOD m] := by rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

private theorem possible_of_prime {q r : ℕ} (hp : r.Prime) (rlo : 20 ≤ r) (rhi : r < 2 ^ 64)
    (hex : r ≠ q ∧ r ≠ 257 ∧ r ≠ 331 ∧ r ≠ 661) : possible q r = true := by
  obtain ⟨hq, h257, h331, h661⟩ := hex
  have noSmall {d : ℕ} (hd : 1 < d) (hdr : d < r) : r % d ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have fermat {a : ℕ} (ha : 0 < a) (har : a < r) : modPow r a 64 (r - 1) = 1 := by
    have nc : ¬ r ∣ a := fun h => (not_le_of_gt har) (Nat.le_of_dvd ha h)
    have hf := Nat.ModEq.pow_card_sub_one_eq_one hp ((hp.coprime_iff_not_dvd).mpr nc).symm
    have hc := modPow_modEq (m := r) (a := a) (fuel := 64) (e := r - 1) (by omega)
    have eq := hc.trans hf
    change modPow r a 64 (r - 1) % r = 1 % r at eq
    rwa [Nat.mod_eq_of_lt (modPow_lt hp.pos), Nat.mod_eq_of_lt hp.one_lt] at eq
  simp [possible, hq, h257, h331, h661, noSmall (d := 3) (by omega) (by omega),
    noSmall (d := 5) (by omega) (by omega), noSmall (d := 7) (by omega) (by omega),
    noSmall (d := 11) (by omega) (by omega), noSmall (d := 13) (by omega) (by omega),
    noSmall (d := 17) (by omega) (by omega), noSmall (d := 19) (by omega) (by omega),
    fermat (a := 2) (by omega) (by omega), fermat (a := 3) (by omega) (by omega),
    fermat (a := 5) (by omega) (by omega)]

private def weight (r : ℕ) : ℚ := 1 / ((r : ℚ) - 1)

private theorem weight_nonneg (r : ℕ) (hr : 2 ≤ r) : 0 ≤ weight r := by
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  exact div_nonneg zero_le_one (by linarith)

private theorem weight_antitone {a r : ℕ} (ha : 2 ≤ a) (har : a ≤ r) : weight r ≤ weight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have har' : (a : ℚ) ≤ r := by exact_mod_cast har
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

private theorem weight_doubles {a r : ℕ} (ha : 2 ≤ a) (h : 2 * a ≤ r + 1) :
    2 * weight r ≤ weight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (2 : ℚ) * a ≤ (r : ℚ) + 1 := by exact_mod_cast h
  simp only [weight, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

private theorem smooth_gap {r s e f : ℕ} (hr : r + 1 = 2 ^ e) (hs : s + 1 = 2 ^ f)
    (h : r < s) : 2 * r + 1 ≤ s := by
  have hef : e < f := by
    by_contra! hle
    have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle
    omega
  have power := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hef)
  rw [pow_succ, ← hr, ← hs] at power
  omega

private theorem smooth_bound (P : Finset ℕ) (lo : ℕ) (hlo : 2 ≤ lo)
    (floor : ∀ r ∈ P, lo ≤ r) (powers : ∀ r ∈ P, ∃ e : ℕ, r + 1 = 2 ^ e) :
    ∑ r ∈ P, 2 * weight r ≤ 4 * weight lo := by
  revert lo
  induction P using Finset.strongInductionOn
  rename_i P ih
  intro lo hlo floor
  by_cases hn : P.Nonempty
  · let r := P.min' hn
    have hr : r ∈ P := P.min'_mem hn
    have hr2 := hlo.trans (floor r hr)
    have ft (s : ℕ) (hs : s ∈ P.erase r) : 2 * r + 1 ≤ s := by
      have hsm := mem_of_mem_erase hs
      have hlt : r < s := lt_of_le_of_ne (P.min'_le s hsm) (mem_erase.mp hs).1.symm
      obtain ⟨e, he⟩ := powers r hr
      obtain ⟨f, hf⟩ := powers s hsm
      exact smooth_gap he hf hlt
    have tail := ih (P.erase r) (erase_ssubset hr)
      (fun s hs => powers s (mem_of_mem_erase hs)) (2 * r + 1) (by omega) ft
    have halve : 2 * weight (2 * r + 1) ≤ weight r := weight_doubles hr2 (by omega)
    have mono := weight_antitone hlo (floor r hr)
    rw [← add_sum_erase P (fun r => 2 * weight r) hr]
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn, weight_nonneg lo hlo]

private def owner (r : ℕ) : ℕ := if h : (slots r).Nonempty then (slots r).min' h else 0

private theorem owner_mem {r : ℕ} (h : (slots r).Nonempty) : owner r ∈ slots r := by
  simpa only [owner, dif_pos h] using (slots r).min'_mem h

/-- Charge each term with an odd predecessor to that predecessor. An internal
predecessor pays at most its own weight, and each available predecessor pays at most
`2 * weight L`. Roots that have no predecessor use either a factor of three or a
geometrically spaced power of two. -/
private theorem weight_bound {q lo b L : ℕ} {O T : Finset ℕ} (st : State q lo b O T)
    (hL : 3 ≤ L) (far : ∀ r ∈ T, L ≤ r) :
    ∑ r ∈ T, weight r ≤ (allowance O.card b : ℚ) * weight L := by
  let charged := T.filter (fun r => (slots r).Nonempty)
  let smooth := T.filter (fun r => slots r = ∅ ∧ cost r = 0)
  let fee := fun c : ℕ => if c ∈ T then weight c else 2 * weight L
  have hL2 : 2 ≤ L := by omega
  have nL := weight_nonneg L hL2
  have pr (r : ℕ) (hr : r ∈ charged) := mem_filter.mp hr
  have hm (r : ℕ) (hr : r ∈ charged) := owner_mem (pr r hr).2
  have hi : Set.InjOn owner (↑charged : Set ℕ) := by
    intro r hr s hs he
    exact st.unique r (pr r hr).1 s (pr s hs).1 _ (hm r hr) (he ▸ hm s hs)
  have sub : charged.image owner ⊆ O ∪ T := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hc
    exact st.support r (pr r hr).1 (hm r hr)
  have fees : ∑ r ∈ charged, 2 * weight r ≤ (O.card : ℚ) * (2 * weight L) + ∑ r ∈ T, weight r := by
    calc
      _ ≤ ∑ r ∈ charged, fee (owner r) := by
        apply sum_le_sum
        intro r hr
        have rmem := (pr r hr).1
        have hrL := far r rmem
        by_cases hc : owner r ∈ T
        · simp only [fee, if_pos hc]
          exact weight_doubles (hL2.trans (far _ hc)) (factor_lt (st.prime r rmem) (hL.trans hrL) (hm r hr))
        · simp only [fee, if_neg hc]
          linarith [weight_antitone hL2 hrL]
      _ = ∑ c ∈ charged.image owner, fee c := (sum_image hi).symm
      _ ≤ ∑ c ∈ O ∪ T, fee c := sum_le_sum_of_subset_of_nonneg sub (fun c _ _ => by
        by_cases hc : c ∈ T
        · simpa only [fee, if_pos hc] using weight_nonneg c (hL2.trans (far c hc))
        · simp only [fee, if_neg hc]
          linarith)
      _ = _ := by
        rw [sum_union st.disjoint]
        congr 1
        · rw [show (∑ c ∈ O, fee c) = ∑ _c ∈ O, 2 * weight L from
            sum_congr rfl fun c hc => if_neg (disjoint_left.mp st.disjoint hc)]
          simp only [sum_const, nsmul_eq_mul]
        · exact sum_congr rfl fun c hc => if_pos hc
  have smoothMass : (∑ r ∈ smooth, 2 * weight r) ≤ 4 * weight L := by
    apply smooth_bound smooth L hL2
    · exact fun r hr => far r (mem_filter.mp hr).1
    · intro r hr
      obtain ⟨hrt, he, hc⟩ := mem_filter.mp hr
      exact ⟨(r + 1).factorization 2, by simpa only [he, hc, pow_zero, prod_empty, mul_one] using shape (st.square r hrt)⟩
  have splitMass : ∑ r ∈ T, 2 * weight r ≤
      (∑ r ∈ charged, 2 * weight r) + (∑ r ∈ T, (cost r : ℚ)) * (2 * weight L) +
        ∑ r ∈ smooth, 2 * weight r := by
    calc
      _ ≤ ∑ r ∈ T, ((if (slots r).Nonempty then 2 * weight r else 0) +
          (cost r : ℚ) * (2 * weight L) + (if slots r = ∅ ∧ cost r = 0 then 2 * weight r else 0)) := by
        apply sum_le_sum
        intro r hr
        have nonneg : 0 ≤ (cost r : ℚ) * (2 * weight L) := by positivity
        by_cases h : (slots r).Nonempty
        · have ne := Finset.nonempty_iff_ne_empty.mp h
          simp only [if_pos h, ne, false_and, if_false, add_zero, le_add_iff_nonneg_right]
          exact nonneg
        · have empty := Finset.not_nonempty_iff_eq_empty.mp h
          by_cases hc : cost r = 0
          · simp [empty, hc]
          · simp [empty, hc]
            have mono := weight_antitone hL2 (far r hr)
            have one : (1 : ℚ) ≤ cost r := by exact_mod_cast (show 1 ≤ cost r by omega)
            have pay := mul_le_mul_of_nonneg_right one (show 0 ≤ 2 * weight L by positivity)
            linarith
      _ = _ := by simp only [charged, smooth, sum_add_distrib, sum_filter, ← sum_mul]
  have budgetQ : (∑ r ∈ T, (cost r : ℚ)) ≤ b := by exact_mod_cast st.budget
  have budgetMass := mul_le_mul_of_nonneg_right budgetQ (show 0 ≤ 2 * weight L by positivity)
  simp only [← mul_sum] at splitMass fees smoothMass
  push_cast [allowance]
  nlinarith only [splitMass, fees, smoothMass, budgetMass]

private theorem alpha_pos {r : ℕ} (hr : 0 < r) : 0 < alpha r := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  exact div_pos (by linarith) hr'

private theorem mass_pos {T : Finset ℕ} (hp : ∀ r ∈ T, r.Prime) : 0 < mass T :=
  prod_pos fun r hr => alpha_pos (hp r hr).pos

private theorem mass_ge_one {T : Finset ℕ} (hp : ∀ r ∈ T, r.Prime) : 1 ≤ mass T := by
  calc
    (1 : ℚ) = ∏ _r ∈ T, (1 : ℚ) := by simp
    _ ≤ mass T := by
      apply prod_le_prod (fun _ _ => zero_le_one)
      intro r hr
      have hp' : (0 : ℚ) < r := by exact_mod_cast (hp r hr).pos
      exact (le_div_iff₀ hp').mpr (by simp)

private theorem one_sub_sum_le_prod (T : Finset ℕ) (g : ℕ → ℚ)
    (ge : ∀ r ∈ T, 0 ≤ g r) (le : ∀ r ∈ T, g r ≤ 1) :
    1 - (∑ r ∈ T, g r) ≤ ∏ r ∈ T, (1 - g r) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert r T hr ih =>
    have gr0 := ge r (mem_insert_self r T)
    have gr1 := le r (mem_insert_self r T)
    have gt := fun s hs => ge s (mem_insert_of_mem hs)
    have sum0 : 0 ≤ ∑ s ∈ T, g s := sum_nonneg gt
    rw [sum_insert hr, prod_insert hr]
    calc
      _ ≤ (1 - g r) * (1 - ∑ s ∈ T, g s) := by nlinarith [mul_nonneg gr0 sum0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih gt fun s hs => le s (mem_insert_of_mem hs)) (by linarith)

private theorem mass_deficit {T : Finset ℕ} (hp : ∀ r ∈ T, r.Prime) :
    (1 - ∑ r ∈ T, weight r) * mass T ≤ 1 := by
  have ge (r : ℕ) (hr : r ∈ T) := weight_nonneg r (hp r hr).two_le
  have wt (r : ℕ) (hr : r ∈ T) : weight r ≤ 1 := by
    have r2 : (2 : ℚ) ≤ r := by exact_mod_cast (hp r hr).two_le
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc
    _ ≤ (∏ r ∈ T, (1 - weight r)) * mass T :=
      mul_le_mul_of_nonneg_right (one_sub_sum_le_prod T weight ge wt) (mass_pos hp).le
    _ = ∏ r ∈ T, ((1 - weight r) * alpha r) := by rw [mass, prod_mul_distrib]
    _ ≤ ∏ _r ∈ T, (1 : ℚ) := by
      apply prod_le_prod
      · exact fun r hr => mul_nonneg (sub_nonneg.mpr (wt r hr)) (alpha_pos (hp r hr).pos).le
      · intro r hr
        have r2 : (2 : ℚ) ≤ r := by exact_mod_cast (hp r hr).two_le
        have recip : 1 / ((r : ℚ) + 1) ≤ weight r := by
          unfold weight
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          linarith
        calc
          _ ≤ (1 - 1 / ((r : ℚ) + 1)) * alpha r :=
            mul_le_mul_of_nonneg_right (sub_le_sub_left recip _) (alpha_pos (hp r hr).pos).le
          _ = 1 := by
            unfold alpha
            field_simp [show (r : ℚ) ≠ 0 by linarith]
            ring
    _ = _ := by simp

private def InWindow (f : Frame) (T : Finset ℕ) : Prop :=
  (lowerNum : ℚ) / lowerDen ≤ (f.top : ℚ) / f.bottom * mass T ∧
  (f.top : ℚ) / f.bottom * mass T < (num : ℚ) / den

private theorem above_interval {q : ℕ} {f : Frame} {T : Finset ℕ}
    (st : State q f.floor f.threes f.available.toFinset T) (hb : 0 < f.bottom)
    (hw : InWindow f T) (high : num * f.bottom ≤ den * f.top) : False := by
  have hb' : (0 : ℚ) < f.bottom := by exact_mod_cast hb
  have pair : (num : ℚ) * f.bottom ≤ (f.top : ℚ) * den := by
    exact_mod_cast (show num * f.bottom ≤ f.top * den by simpa only [mul_comm f.top den] using high)
  have high' := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < den) hb').mpr pair
  have grow : (f.top : ℚ) / f.bottom ≤ (f.top : ℚ) / f.bottom * mass T :=
    le_mul_of_one_le_right (by positivity) (mass_ge_one st.prime)
  exact (not_lt_of_ge (high'.trans grow)) hw.2

private theorem below_interval {q : ℕ} {f : Frame} {T : Finset ℕ}
    (st : State q f.floor f.threes f.available.toFinset T) (hb : 0 < f.bottom)
    (hw : InWindow f T) (drop : lowerDen * f.top < lowerNum * f.bottom)
    (far : ∀ r ∈ T, cutoff f.available.length f.threes f.top f.bottom ≤ r) : False := by
  let C := allowance f.available.length f.threes
  let L := cutoff f.available.length f.threes f.top f.bottom
  have dpos : 0 < lowerNum * f.bottom - lowerDen * f.top := Nat.sub_pos_of_lt drop
  have cut : C * (lowerNum * f.bottom) / (lowerNum * f.bottom - lowerDen * f.top) < L - 1 := by
    dsimp only [L, cutoff, C]
    omega
  have big := (Nat.div_lt_iff_lt_mul dpos).mp cut
  have hL : 3 ≤ L := by
    have bound : 0 < C * (lowerNum * f.bottom) / (lowerNum * f.bottom - lowerDen * f.top) := by
      apply (Nat.le_div_iff_mul_le dpos).mpr
      change 1 * (lowerNum * f.bottom - lowerDen * f.top) ≤ C * (lowerNum * f.bottom)
      rw [one_mul]
      have hc : 1 ≤ C := by dsimp [C, allowance]; omega
      exact Nat.sub_le .. |>.trans (Nat.le_mul_of_pos_left _ hc)
    dsimp only [L, cutoff, C] at bound ⊢
    omega
  have old := f.available.toFinset_card_le
  have budget : (allowance f.available.toFinset.card f.threes : ℚ) ≤ C := by
    exact_mod_cast (show allowance f.available.toFinset.card f.threes ≤ C by unfold C allowance; omega)
  have weights := (weight_bound st hL far).trans
    (mul_le_mul_of_nonneg_right budget (weight_nonneg L (by omega)))
  have massBound : (1 - (C : ℚ) * weight L) * mass T ≤ 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left weights 1) (mass_pos st.prime).le).trans (mass_deficit st.prime)
  let P : ℚ := (lowerNum : ℚ) * f.bottom
  let Q : ℚ := (lowerDen : ℚ) * f.top
  have Ppos : 0 < P := by dsimp [P]; positivity
  have hb' : (0 : ℚ) < f.bottom := by exact_mod_cast hb
  have low : P ≤ Q * mass T := by
    have ht := hw.1
    rw [div_mul_eq_mul_div] at ht
    have ht' := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < lowerDen) hb').mp ht
    exact ht'.trans_eq (by dsimp only [Q]; ring)
  have cross := (show (↑(C * (lowerNum * f.bottom)) : ℚ) <
      ↑((L - 1) * (lowerNum * f.bottom - lowerDen * f.top)) by exact_mod_cast big)
  push_cast [Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_sub drop.le] at cross
  have Lcast : (1 : ℚ) < L := by exact_mod_cast (show 1 < L by omega)
  have Lpos := sub_pos.mpr Lcast
  have divlt : (C : ℚ) * P / ((L : ℚ) - 1) < P - Q := by
    apply (div_lt_iff₀ Lpos).mpr
    rw [mul_comm (P - Q)]
    norm_num [P, Q] at cross ⊢
    exact cross
  have margin : Q < P * (1 - (C : ℚ) * weight L) := by
    calc
      Q < P - (C : ℚ) * P / ((L : ℚ) - 1) := by linarith
      _ = _ := by unfold weight; ring
  have contr : Q * mass T < P := by
    calc
      _ < (P * (1 - (C : ℚ) * weight L)) * mass T := mul_lt_mul_of_pos_right margin (mass_pos st.prime)
      _ = P * ((1 - (C : ℚ) * weight L) * mass T) := by ring
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left massBound Ppos.le
      _ = _ := mul_one _
  exact (not_lt_of_ge low) contr

private theorem window_advance {f : Frame} {T : Finset ℕ} {r : ℕ} (hr : r ∈ T)
    (hw : InWindow f T) (rest : List ℕ) :
    InWindow ⟨r :: rest, f.threes - cost r, r + 1, f.top * (r + 1), f.bottom * r⟩ (T.erase r) := by
  have same : (f.top : ℚ) / f.bottom * mass T =
      (↑(f.top * (r + 1)) : ℚ) / ↑(f.bottom * r) * mass (T.erase r) := by
    rw [mass, ← mul_prod_erase T alpha hr]
    simp only [alpha, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, div_mul_div_comm]
    rfl
  exact ⟨hw.1.trans_eq same, same.symm.trans_lt hw.2⟩

private theorem successor_exists {q hi r : ℕ} {f : Frame} {T : Finset ℕ}
    (st : State q f.floor f.threes f.available.toFinset T) (nd : f.available.Nodup)
    (hlo : 20 ≤ f.floor) (hhi : hi < 2 ^ 64) (rr : r ∈ T) (small : r < hi)
    (least : ∀ s ∈ T, r ≤ s) (hb : 0 < f.bottom) (hw : InWindow f T) :
    ∃ g ∈ successors q f hi, g.available.Nodup ∧ 20 ≤ g.floor ∧ 0 < g.bottom ∧
      State q g.floor g.threes g.available.toFinset (T.erase r) ∧ InWindow g (T.erase r) := by
  have floor := st.floor r rr
  have rlo : 20 ≤ r := hlo.trans floor
  have rp := st.prime r rr
  obtain ⟨a, ae⟩ := rp.odd_of_ne_two (by omega)
  have ev : 2 ∣ r + 1 := ⟨a + 1, by omega⟩
  have twoPos := Nat.prime_two.factorization_pos_of_dvd (Nat.add_one_ne_zero r) ev
  let k := (r + 1).factorization 2 - 1
  have hk : (r + 1).factorization 2 = k + 1 := by dsimp only [k]; omega
  let d := ∏ c ∈ slots r, c
  have pos (c : ℕ) (hc : c ∈ slots r) := (mem_slots.mp hc).1.pos
  have dpos : 0 < d := prod_pos pos
  let base := 2 * (3 ^ cost r * d)
  have fac : r + 1 = base * 2 ^ k := by
    rw [shape (st.square r rr), hk, pow_succ]
    dsimp only [base, d]
    ac_rfl
  have basePos : 0 < base := by dsimp only [base]; positivity
  have upto : base * 2 ^ k ≤ hi := by omega
  have kp : k < 64 := by
    by_contra! hk'
    have big := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk'
    have mul := Nat.le_mul_of_pos_left (2 ^ k) basePos
    omega
  have dBound : d ≤ hi / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
    calc
      d * 2 = 2 * d := by ac_rfl
      _ ≤ base := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left d (by positivity))
      _ ≤ base * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ hi := upto
  obtain ⟨rest, part, restNd, eq⟩ := partitions_complete nd (least_support st rr least (by omega)) pos dBound
  let g : Frame := ⟨r :: rest, f.threes - cost r, r + 1, f.top * (r + 1), f.bottom * r⟩
  have allowed := possible_of_prime rp (by omega) (small.trans hhi) (st.excluded r rr)
  refine ⟨g, ?_, ?_, by change 20 ≤ r + 1; omega, Nat.mul_pos hb rp.pos, ?_, window_advance rr hw rest⟩
  · apply List.mem_flatMap.mpr
    refine ⟨(d, rest), part, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨cost r, List.mem_range.mpr (Nat.lt_succ_of_le (cost_le st rr)), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨r + 1, ?_, ?_⟩
    · rw [fac]
      exact doubles_complete kp (fac ▸ Nat.lt_succ_of_le floor) upto
    · simp [allowed, g]
  · apply List.nodup_cons.mpr ⟨?_, restNd⟩
    intro h
    have hrO := List.mem_toFinset.mpr h
    rw [eq] at hrO
    exact disjoint_left.mp st.disjoint (mem_sdiff.mp hrO).1 rr
  · change State q (r + 1) (f.threes - cost r) (r :: rest).toFinset (T.erase r)
    rw [List.toFinset_cons, eq]
    exact advance st rr least

set_option maxHeartbeats 600000 in
private theorem search_sound {q fuel : ℕ} {f : Frame} {T : Finset ℕ}
    (nd : f.available.Nodup) (hlo : 20 ≤ f.floor) (hb : 0 < f.bottom)
    (st : State q f.floor f.threes f.available.toFinset T) (hw : InWindow f T)
    (checked : search q fuel f = true) : False := by
  induction fuel generalizing f T with
  | zero => simp [search] at checked
  | succ fuel ih =>
    rw [search] at checked
    by_cases high : num * f.bottom ≤ den * f.top
    · exact above_interval st hb hw high
    by_cases drop : lowerNum * f.bottom ≤ lowerDen * f.top
    · simp [next, high, drop] at checked
    let hi := cutoff f.available.length f.threes f.top f.bottom
    by_cases far : hi ≤ f.floor
    · exact below_interval st hb hw (not_le.mp drop) (fun r hr => far.trans (st.floor r hr))
    by_cases large : 2 ^ 64 ≤ hi
    · have hnext : next q f = none := by
        dsimp only [hi] at far large
        simp only [next, if_neg high, if_neg drop, if_neg far, if_pos large]
      simp [hnext] at checked
    have e : ∃ r ∈ T, r < hi := by
      by_contra! h
      exact below_interval st hb hw (not_le.mp drop) h
    obtain ⟨s, hs, small⟩ := e
    have hn : T.Nonempty := ⟨s, hs⟩
    let r := T.min' hn
    have rr : r ∈ T := T.min'_mem hn
    have least : ∀ s ∈ T, r ≤ s := fun s hs => T.min'_le s hs
    obtain ⟨g, hg, gnd, glo, gb, sg, wg⟩ :=
      successor_exists st nd hlo (not_le.mp large) rr ((least s hs).trans_lt small) least hb hw
    have step : next q f = some (successors q f hi) := by
      dsimp only [hi] at far large ⊢
      simp only [next, if_neg high, if_neg drop, if_neg far, if_neg large]
    rw [step] at checked
    exact ih gnd glo gb sg wg (List.all_eq_true.mp checked g hg)

private theorem search_of_frontier {q depth fuel : ℕ} {f : Frame}
    (checked : (frontier q depth f).all (search q fuel) = true) : search q (depth + fuel) f = true := by
  induction depth generalizing f with
  | zero =>
    rw [Nat.zero_add]
    exact List.all_eq_true.mp checked f (by simp [frontier])
  | succ depth ih =>
    rw [Nat.succ_add, search]
    cases hn : next q f with
    | none =>
      have base := List.all_eq_true.mp checked f (by simp [frontier, hn])
      cases fuel <;> simp [search, hn] at base
    | some fs =>
      apply List.all_eq_true.mpr
      intro c hc
      apply ih
      apply List.all_eq_true.mpr
      intro y hy
      apply List.all_eq_true.mp checked
      rw [frontier, hn]
      exact List.mem_flatMap.mpr ⟨c, hc, hy⟩

private theorem square_from_two {S : Finset ℕ} {r s c : ℕ} (hr : r ∈ S) (hs : s ∈ S)
    (hne : r ≠ s) (dr : c ∣ r + 1) (ds : c ∣ s + 1) : c ^ 2 ∣ ∏ t ∈ S, (t + 1) := by
  rw [pow_two, ← mul_prod_erase S (fun t => t + 1) hr]
  exact Nat.mul_dvd_mul dr (ds.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm, hs⟩)))

private theorem mass_ratio (S : Finset ℕ) :
    mass S = (↑(∏ r ∈ S, (r + 1)) : ℚ) / ↑(∏ r ∈ S, r) := by
  simp only [mass, alpha, Nat.cast_prod, Nat.cast_add, Nat.cast_one, prod_div_distrib]

private theorem input_window {S : Finset ℕ} (pr : ∀ r ∈ S, r.Prime)
    (hlo : num * (∏ r ∈ S, r) * 2 ^ 424 ≤ den * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1))
    (hhi : den * (∏ r ∈ S, (r + 1)) < num * (∏ r ∈ S, r)) :
    (lowerNum : ℚ) / lowerDen ≤ mass S ∧ mass S < (num : ℚ) / den := by
  have ppos : 0 < ∏ r ∈ S, r := prod_pos fun r hr => (pr r hr).pos
  have ppos' : (0 : ℚ) < (↑(∏ r ∈ S, r) : ℚ) := by exact_mod_cast ppos
  rw [mass_ratio]
  constructor
  · have relax : (lowerNum : ℚ) / lowerDen ≤
        ((num : ℚ) * 2 ^ 424) / ((den : ℚ) * (2 ^ 424 + 1)) := by
      have hNat : lowerNum * (den * (2 ^ 424 + 1)) ≤ (num * 2 ^ 424) * lowerDen := by
        decide +kernel
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact_mod_cast hNat
    apply relax.trans
    apply (div_le_div_iff₀ (by positivity) ppos').mpr
    exact_mod_cast (show num * 2 ^ 424 * (∏ r ∈ S, r) ≤
        (∏ r ∈ S, (r + 1)) * (den * (2 ^ 424 + 1)) from by convert hlo using 1 <;> ac_rfl)
  · apply (div_lt_div_iff₀ ppos' (by norm_num : (0 : ℚ) < den)).mpr
    exact_mod_cast (show (∏ r ∈ S, (r + 1)) * den < num * (∏ r ∈ S, r) by simpa only [mul_comm den] using hhi)

set_option maxHeartbeats 600000 in
private theorem initial_state {S : Finset ℕ} {q d : ℕ} {O : List ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ 191 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ))
    (h191 : 191 ∈ S) (hq : q ∈ S) (different : q ≠ 191)
    (hcl : ∀ r ∈ S, ∀ c : ℕ, c.Prime → c ∣ r + 1 →
      c ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ c ∈ S)
    (hsq : ∀ c ∈ S, ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hsp : ∀ c ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      c ∣ ∏ r ∈ S, (r + 1) ∧ ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (h3 : ∑ r ∈ S, cost r = 2) (c3 : cost q = 0) (h127 : 127 ∣ q + 1) (hd : d ∣ q + 1)
    (hO : O.toFinset = insert 191 (insert q ((({31, 47, 71, 73, 127} : Finset ℕ).erase 127).erase d))) :
    State q 192 1 O.toFinset ((S.erase 191).erase q) := by
  let T := (S.erase 191).erase q
  let K : Finset ℕ := {31, 47, 71, 73, 127}
  have tm {r : ℕ} (hr : r ∈ T) : r ∈ S ∧ r ≠ 191 ∧ r ≠ q := by
    obtain ⟨hq, hr⟩ := mem_erase.mp hr
    obtain ⟨hn, hr⟩ := mem_erase.mp hr
    exact ⟨hr, hn, hq⟩
  have cover {r c : ℕ} (hr : r ∈ S) (hc : c ∈ slots r) : c ∈ K ∨ c ∈ S := by
    obtain ⟨cp, c2, c3, cd⟩ := mem_slots.mp hc
    rcases hcl r hr c cp cd with h | h
    · left
      simp only [K, mem_insert, mem_singleton] at h ⊢
      tauto
    · exact Or.inr h
  have square {r c : ℕ} (hr : r ∈ S) (hc : c ∈ slots r) : ¬ c ^ 2 ∣ ∏ t ∈ S, (t + 1) := by
    rcases cover hr hc with h | h
    · exact (hsp c h).2
    · exact hsq c h
  have unique {r s c : ℕ} (hr : r ∈ S) (hs : s ∈ S) (hc : c ∈ slots r) (hc' : c ∈ slots s) : r = s := by
    by_contra h
    exact square hr hc (square_from_two hr hs h (mem_slots.mp hc).2.2.2 (mem_slots.mp hc').2.2.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r hr => (hS r (tm hr).1).1
  · intro r hr
    obtain ⟨hs, hne, _⟩ := tm hr
    have := (hS r hs).2.1
    omega
  · intro r hr
    obtain ⟨hs, _, nq⟩ := tm hr
    have ex := (hS r hs).2.2
    simp only [mem_insert, mem_singleton, not_or] at ex
    exact ⟨nq, ex⟩
  · apply disjoint_left.mpr
    intro r ho hr
    obtain ⟨hs, n191, nq⟩ := tm hr
    rw [hO] at ho
    rcases mem_insert.mp ho with h | h
    · exact n191 h
    rcases mem_insert.mp h with h | h
    · exact nq h
    have hm : r ∈ K := mem_of_mem_erase (mem_of_mem_erase h)
    have low := (hS r hs).2.1
    simp only [K, mem_insert, mem_singleton] at hm
    rcases hm with h | h | h | h | h <;> omega
  · intro r hr c hc
    obtain ⟨hs, _, nq⟩ := tm hr
    rcases cover hs hc with hk | cs
    · have unused (hit : c ∣ q + 1) : False :=
        square hs hc (square_from_two hs hq nq (mem_slots.mp hc).2.2.2 hit)
      have nd : c ≠ d := fun he => unused (he.symm ▸ hd)
      have n127 : c ≠ 127 := fun he => unused (he.symm ▸ h127)
      apply mem_union_left
      rw [hO]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨nd, mem_erase.mpr ⟨n127, hk⟩⟩))
    · by_cases c191 : c = 191
      · exact mem_union_left _ (hO ▸ mem_insert.mpr (Or.inl c191))
      by_cases cq : c = q
      · exact mem_union_left _ (hO ▸ mem_insert_of_mem (mem_insert.mpr (Or.inl cq)))
      exact mem_union_right _ (mem_erase.mpr ⟨cq, mem_erase.mpr ⟨c191, cs⟩⟩)
  · intro r hr c hc h
    exact square (tm hr).1 hc (h.trans (dvd_prod_of_mem _ (tm hr).1))
  · exact fun r hr s hs c hc hc' => unique (tm hr).1 (tm hs).1 hc hc'
  · have eq := h3
    have qmem : q ∈ S.erase 191 := mem_erase.mpr ⟨different, hq⟩
    have firstCost : cost 191 = 1 := by decide +kernel
    rw [← add_sum_erase S cost h191, ← add_sum_erase (S.erase 191) cost qmem, firstCost, c3] at eq
    change ∑ r ∈ (S.erase 191).erase q, cost r ≤ 1
    omega

private theorem initial_window {S : Finset ℕ} {q : ℕ} {O : List ℕ} (h191 : 191 ∈ S)
    (hq : q ∈ S.erase 191) (hw : (lowerNum : ℚ) / lowerDen ≤ mass S ∧ mass S < (num : ℚ) / den) :
    InWindow (initial q O) ((S.erase 191).erase q) := by
  have same : mass S = ((initial q O).top : ℚ) / (initial q O).bottom * mass ((S.erase 191).erase q) := by
    rw [mass, ← mul_prod_erase S alpha h191, ← mul_prod_erase (S.erase 191) alpha hq]
    change alpha 191 * (alpha q * mass _) = _
    have a191 : alpha 191 = (192 : ℚ) / 191 := by norm_num [alpha]
    rw [← mul_assoc, a191, alpha, div_mul_div_comm]
    simp only [initial, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨hw.1.trans_eq same, same.symm.trans_lt hw.2⟩

private theorem all_split (n : ℕ) {l : List Frame} {p : Frame → Bool}
    (h₁ : (l.take n).all p = true) (h₂ : (l.drop n).all p = true) : l.all p = true := by
  calc
    l.all p = ((l.take n) ++ (l.drop n)).all p := congrArg (·.all p) (List.take_append_drop n l).symm
    _ = true := by simp only [List.all_append, h₁, h₂, Bool.true_and]

private theorem all_single {l : List Frame} {p : Frame → Bool} {f : Frame}
    (h : l = [f]) (hf : p f = true) : l.all p = true := by
  simp [h, hf]

/-- The nonterminal states are checked in batches. Each explicitly displayed state equals
its singleton slice of the preceding frontier, and its own successors are checked separately. -/
private def frame7873_1 : Frame :=
  ⟨[131071, 9343, 1531, 191, 7873, 47, 71], 0, 131072,
    1089254555379849756672,
    1079793092844708675067⟩

private def frame7873_2 : Frame :=
  ⟨[524287, 131071, 9343, 1531, 191, 7873, 47, 71], 0, 524288,
    571083092330990669226049536,
    566121481268273777124852229⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7873_2 : search 7873 27 frame7873_2 = true := by
  apply search_of_frontier (depth := 1) (fuel := 26)
  refine all_split 1 ?_ ?_
  · decide +kernel
  refine all_split 6 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7873_1 : search 7873 28 frame7873_1 = true := by
  apply search_of_frontier (depth := 1) (fuel := 27)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame7873_2) (by decide +kernel) checked7873_2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem searched7873 : search 7873 32 first7873 = true := by
  apply search_of_frontier (depth := 4) (fuel := 28)
  refine all_split 6 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame7873_1) (by decide +kernel) checked7873_1
  decide +kernel

private def frame18541_1 : Frame :=
  ⟨[23311, 8191, 1531, 191, 18541, 71], 0, 23312,
    399960657053538582528,
    396495548790379087663⟩

private def frame18541_2 : Frame :=
  ⟨[131071, 23311, 8191, 1531, 191, 18541, 71], 0, 131072,
    52423643241321409089110016,
    51969068075503777399077073⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_2 : search 18541 27 frame18541_2 = true := by
  apply search_of_frontier (depth := 1) (fuel := 26)
  refine all_split 3 ?_ ?_
  · decide +kernel
  decide +kernel

private def frame18541_3 : Frame :=
  ⟨[48991, 23311, 8191, 191, 18541, 71], 0, 48992,
    19594872510366962235211776,
    19424713430789461883698033⟩

private def frame18541_4 : Frame :=
  ⟨[524287, 48991, 23311, 8191, 191, 18541, 71], 0, 524288,
    10273356518715273896374711615488,
    10184124730488314602618390627471⟩

private def frame18541_5 : Frame :=
  ⟨[745951, 524287, 48991, 8191, 191, 18541, 71], 0, 745952,
    7663430841848695993548508878996504576,
    7596858026832488766137791106952619921⟩

private def frame18541_6 : Frame :=
  ⟨[1048447, 745951, 524287, 48991, 191, 18541, 71], 0, 1048448,
    8034708739274581617043947037166127229698048,
    7964903007658442349390868672711153498312687⟩

private def frame18541_7 : Frame :=
  ⟨[1048573, 1048447, 745951, 48991, 191, 18541, 71], 0, 1048574,
    8424986681576105144510239720549434693753400983552,
    8351782241449435869627831336750752357186229145651⟩

private def frame18541_8 : Frame :=
  ⟨[2096893, 1048573, 745951, 48991, 191, 18541, 71], 0, 2096894,
    17666304022676845420892654608581786312723344002004287488,
    17512793719619631928971512135213295362517303591911562343⟩

private def frame18541_9 : Frame :=
  ⟨[25083391, 2096893, 1048573, 745951, 191, 18541, 71], 0, 25083392,
    443130828991980203015655445467663510142274225153122328742199296,
    439280252371563598950476666748799955976508270261622155670345113⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_9 : search 18541 21 frame18541_9 = true := by
  apply search_of_frontier (depth := 1) (fuel := 20)
  refine all_split 2 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_8 : search 18541 22 frame18541_8 = true := by
  apply search_of_frontier (depth := 1) (fuel := 21)
  refine all_split 4 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_9) (by decide +kernel) checked18541_9
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_7 : search 18541 23 frame18541_7 = true := by
  apply search_of_frontier (depth := 1) (fuel := 22)
  refine all_split 5 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_8) (by decide +kernel) checked18541_8
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_6 : search 18541 24 frame18541_6 = true := by
  apply search_of_frontier (depth := 1) (fuel := 23)
  refine all_split 4 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_7) (by decide +kernel) checked18541_7
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_5 : search 18541 25 frame18541_5 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 3 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_6) (by decide +kernel) checked18541_6
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_4 : search 18541 26 frame18541_4 = true := by
  apply search_of_frontier (depth := 1) (fuel := 25)
  refine all_split 4 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_5) (by decide +kernel) checked18541_5
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_3 : search 18541 27 frame18541_3 = true := by
  apply search_of_frontier (depth := 1) (fuel := 26)
  refine all_split 1 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_4) (by decide +kernel) checked18541_4
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_1 : search 18541 28 frame18541_1 = true := by
  apply search_of_frontier (depth := 1) (fuel := 27)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_2) (by decide +kernel) checked18541_2
  refine all_split 1 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_3) (by decide +kernel) checked18541_3
  decide +kernel

private def frame18541_10 : Frame :=
  ⟨[16381, 1531, 191, 18541, 31, 47, 71], 0, 16382,
    281063636060872900608,
    278623550458375866973⟩

private def frame18541_11 : Frame :=
  ⟨[131071, 16381, 1531, 191, 18541, 31, 47, 71], 0, 131072,
    36839572905770732828491776,
    36519467382129783260018083⟩

private def frame18541_12 : Frame :=
  ⟨[3135487, 131071, 16381, 191, 18541, 31, 47, 71], 0, 3135488,
    115510038771169263534942021746688,
    114506315223591967724604319011421⟩

private def frame18541_13 : Frame :=
  ⟨[260046847, 3135487, 131071, 16381, 191, 18541, 47, 71], 0, 260046848,
    30038021494800360256743010617973668839424,
    29777006235483191221309117481502188039587⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_13 : search 18541 25 frame18541_13 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 15 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_12 : search 18541 26 frame18541_12 = true := by
  apply search_of_frontier (depth := 1) (fuel := 25)
  refine all_split 1 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_13) (by decide +kernel) checked18541_13
  decide +kernel

private def frame18541_14 : Frame :=
  ⟨[4194271, 16381, 1531, 191, 18541, 31, 47, 71], 0, 4194272,
    154515189130632823122023858307072,
    153172542976312868163779305002493⟩

private def frame18541_15 : Frame :=
  ⟨[18420991, 4194271, 16381, 191, 18541, 31, 71], 0, 18420992,
    2846323062853874189668216517683706855424,
    2821590035613772557629165103437178530563⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_15 : search 18541 25 frame18541_15 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 6 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_14 : search 18541 26 frame18541_14 = true := by
  apply search_of_frontier (depth := 1) (fuel := 25)
  refine all_split 6 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_15) (by decide +kernel) checked18541_15
  refine all_split 3 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_11 : search 18541 27 frame18541_11 = true := by
  apply search_of_frontier (depth := 1) (fuel := 26)
  refine all_split 13 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_12) (by decide +kernel) checked18541_12
  refine all_split 8 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_14) (by decide +kernel) checked18541_14
  decide +kernel

private def frame18541_16 : Frame :=
  ⟨[253951, 16381, 1531, 191, 18541, 47, 71], 0, 253952,
    71376672504930794855202816,
    70756729262455009793660323⟩

private def frame18541_17 : Frame :=
  ⟨[524287, 253951, 16381, 1531, 191, 18541, 47, 71], 0, 524288,
    37421932874265156573044573995008,
    37096833314824749719688789764701⟩

private def frame18541_18 : Frame :=
  ⟨[1163263, 524287, 253951, 16381, 1531, 191, 18541, 47], 0, 1163264,
    43531587323049183095786123323728986112,
    43153373612302982833174340648055379363⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_18 : search 18541 25 frame18541_18 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 4 ?_ ?_
  · decide +kernel
  decide +kernel

private def frame18541_19 : Frame :=
  ⟨[770047, 524287, 253951, 16381, 1531, 191, 18541, 71], 0, 770048,
    28816684565962135288759828115707920384,
    28566305203580854047397193491938710947⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_19 : search 18541 25 frame18541_19 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 4 ?_ ?_
  · decide +kernel
  decide +kernel

private def frame18541_20 : Frame :=
  ⟨[1735807, 524287, 253951, 16381, 1531, 18541, 47], 0, 1735808,
    64957290458612452900743355897126846464,
    64392942945706004336683839095096348707⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_20 : search 18541 25 frame18541_20 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 4 ?_ ?_
  · decide +kernel
  decide +kernel

private def frame18541_21 : Frame :=
  ⟨[1048573, 253951, 16381, 1531, 191, 18541, 47, 71], 0, 1048574,
    39239665841699712288423641132241518592,
    38898737799425732287823233349941821673⟩

private def frame18541_22 : Frame :=
  ⟨[1163263, 1048573, 253951, 16381, 1531, 191, 18541, 47], 0, 1163264,
    45646090645678974115480838478055797883404288,
    45249462428773375618330117896353373304798999⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_22 : search 18541 24 frame18541_22 = true := by
  apply search_of_frontier (depth := 1) (fuel := 23)
  refine all_split 9 ?_ ?_
  · decide +kernel
  decide +kernel

private def frame18541_23 : Frame :=
  ⟨[1735807, 1048573, 253951, 16381, 1531, 18541, 47], 0, 1735808,
    68112525885349094187944063666473885904142336,
    67520701363407782085329583211462463652745111⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_23 : search 18541 24 frame18541_23 = true := by
  apply search_of_frontier (depth := 1) (fuel := 23)
  refine all_split 7 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_21 : search 18541 25 frame18541_21 = true := by
  apply search_of_frontier (depth := 1) (fuel := 24)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_22) (by decide +kernel) checked18541_22
  refine all_split 3 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_23) (by decide +kernel) checked18541_23
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_17 : search 18541 26 frame18541_17 = true := by
  apply search_of_frontier (depth := 1) (fuel := 25)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_18) (by decide +kernel) checked18541_18
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_19) (by decide +kernel) checked18541_19
  refine all_split 2 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_20) (by decide +kernel) checked18541_20
  refine all_split 5 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_21) (by decide +kernel) checked18541_21
  decide +kernel

private def frame18541_24 : Frame :=
  ⟨[507901, 16381, 1531, 191, 18541, 47, 71], 0, 507902,
    36252354718599360568547220652032,
    35937413549130161929209871712023⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_24 : search 18541 26 frame18541_24 = true := by
  apply search_of_frontier (depth := 1) (fuel := 25)
  refine all_split 2 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_16 : search 18541 27 frame18541_16 = true := by
  apply search_of_frontier (depth := 1) (fuel := 26)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_17) (by decide +kernel) checked18541_17
  refine all_split 9 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_24) (by decide +kernel) checked18541_24
  decide +kernel

private def frame18541_25 : Frame :=
  ⟨[195967, 16381, 191, 18541, 31, 47, 71], 0, 195968,
    55079478631577140586348544,
    54601021312676543523097891⟩

private def frame18541_26 : Frame :=
  ⟨[524287, 195967, 16381, 191, 18541, 31, 47, 71], 0, 524288,
    28877509692792315883735505436672,
    28626605660959246974094423978717⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_26 : search 18541 26 frame18541_26 = true := by
  apply search_of_frontier (depth := 1) (fuel := 25)
  refine all_split 4 ?_ ?_
  · decide +kernel
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_25 : search 18541 27 frame18541_25 = true := by
  apply search_of_frontier (depth := 1) (fuel := 26)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_26) (by decide +kernel) checked18541_26
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18541_10 : search 18541 28 frame18541_10 = true := by
  apply search_of_frontier (depth := 1) (fuel := 27)
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_11) (by decide +kernel) checked18541_11
  refine all_split 6 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_16) (by decide +kernel) checked18541_16
  refine all_split 6 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_25) (by decide +kernel) checked18541_25
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem searched18541 : search 18541 32 first18541 = true := by
  apply search_of_frontier (depth := 4) (fuel := 28)
  refine all_split 14 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_1) (by decide +kernel) checked18541_1
  refine all_split 2 ?_ ?_
  · decide +kernel
  refine all_split 1 ?_ ?_
  · exact all_single (f := frame18541_10) (by decide +kernel) checked18541_10
  refine all_split 55 ?_ ?_
  · decide +kernel
  decide +kernel

end OMA.Erdos1052Interval191

open OMA.Erdos1052Interval191 Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro S hS h191 hcl hsq hsp h3 hq hlo hhi
  obtain ⟨q, hq, h127, supplier⟩ := hq
  have hw := input_window (fun r hr => (hS r hr).1) hlo hhi
  have solve (O : List ℕ) (d fuel : ℕ) (dq : q ≠ 191) (nd : O.Nodup) (hd : d ∣ q + 1)
      (c3 : cost q = 0)
      (hO : O.toFinset = insert 191 (insert q ((({31, 47, 71, 73, 127} : Finset ℕ).erase 127).erase d)))
      (hc : search q fuel (initial q O) = true) : False := by
    have st := initial_state hS h191 hq dq hcl hsq hsp h3 c3 h127 hd hO
    apply search_sound nd (by decide : 20 ≤ 192) (Nat.mul_pos (by decide) (hS q hq).1.pos) st
      (initial_window h191 (mem_erase.mpr ⟨dq, hq⟩) hw) hc
  rcases supplier with rfl | rfl
  · exact solve [191, 7873, 47, 71, 73] 31 _ (by decide) (by decide) (by decide)
      (Nat.factorization_eq_zero_of_not_dvd (by decide)) (by decide) searched7873
  · exact solve [191, 18541, 31, 47, 71] 73 _ (by decide) (by decide) (by decide)
      (Nat.factorization_eq_zero_of_not_dvd (by decide)) (by decide) searched18541
