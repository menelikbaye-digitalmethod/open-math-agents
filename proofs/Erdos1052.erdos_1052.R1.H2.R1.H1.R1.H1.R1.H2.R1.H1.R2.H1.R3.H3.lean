import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

/-! Exact H3 with witness 255, by a finite rational forest replay.
The six-prime cancellation is due to @studer and @npnelson (PRs 35627 and 42323).
The path bound follows Graham and its Lean formulation by @adammcarter.
The prior dyadic search appears in note #212760. -/

/- Dyadic support search adapted from the exponent-eleven band and uniform replay. -/
namespace H3Band

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def banned : Finset ℕ := {7, 17, 19, 67, 83, 331, 661}

def required : List ℕ := [5, 11, 23, 31]

def kids (p : ℕ) : Finset ℕ := ((p + 1).primeFactors.erase 2).erase 3

def charge (p : ℕ) : ℕ := (p + 1).factorization 3

def used (P : Finset ℕ) : ℕ := ∑ p ∈ P, charge p

def pref (P : Finset ℕ) (X : ℕ) : Finset ℕ := P.filter (· ≤ X)

def frontier (W : Finset ℕ) : Finset ℕ := W.filter fun q => ∀ p ∈ W, ¬ q ∣ p + 1

def factor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

def weight (W : Finset ℕ) : ℚ := ∏ p ∈ W, factor p

structure Support (b : ℕ) (reserved P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ banned
  closed : ∀ p ∈ P, kids p ⊆ P
  noSquare : ∀ p ∈ P, ∀ q ∈ kids p, ¬ q * q ∣ p + 1
  unique : ∀ p ∈ P, ∀ p' ∈ P, ∀ q ∈ kids p, q ∣ p' + 1 → p = p'
  budget : used P ≤ b
  reserve : ∀ q ∈ reserved, ∀ p ∈ P, ¬ q ∣ p + 1

lemma kids_dvd {p q : ℕ} (h : q ∈ kids p) : q ∣ p + 1 :=
  Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_erase.mp h).2).2

lemma mem_kids {p q : ℕ} (hq : q.Prime) (h3 : 3 < q) (h : q ∣ p + 1) :
    q ∈ kids p := by
  exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
    Nat.mem_primeFactors.mpr ⟨hq, h, Nat.succ_ne_zero _⟩⟩⟩

/-- Factor the successor using each simple child exactly once. -/
theorem decompose (p : ℕ) (hsq : ∀ q ∈ kids p, ¬q * q ∣ p + 1) :
    p + 1 = 2 ^ (p + 1).factorization 2 * 3 ^ charge p * ∏ q ∈ kids p, q := by
  let W := insert 2 (insert 3 (kids p))
  have hsub : (p + 1).primeFactors ⊆ W := by
    intro q hq
    by_cases h2 : q = 2
    · simp [W, h2]
    by_cases h3 : q = 3
    · simp [W, h3]
    simp [W, kids, h2, h3, hq]
  have he : p + 1 = ∏ q ∈ W, q ^ (p + 1).factorization q := by
    calc
      _ = ∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
      _ = _ := prod_subset hsub (fun q _ hn => by
        have hz := Finsupp.notMem_support_iff.mp
          (show q ∉ (p + 1).factorization.support from hn)
        simp [hz])
  have h2 : 2 ∉ insert 3 (kids p) := by simp [kids]
  have h3 : 3 ∉ kids p := by simp [kids]
  rw [show W = insert 2 (insert 3 (kids p)) from rfl, prod_insert h2, prod_insert h3,
    ← mul_assoc] at he
  refine he.trans (congrArg (_ * ·) (prod_congr rfl ?_))
  intro q hq
  have hqm := (mem_erase.mp (mem_erase.mp hq).2).2
  have hp := Nat.prime_of_mem_primeFactors hqm
  have hp1 := hp.factorization_pos_of_dvd (Nat.succ_ne_zero p) (Nat.dvd_of_mem_primeFactors hqm)
  have hp2 : ¬2 ≤ (p + 1).factorization q := fun hh =>
    hsq q hq (by
      simpa only [pow_two] using (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hh)
  rw [show (p + 1).factorization q = 1 from
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hp2)) hp1, pow_one]

/-- Binary modular exponentiation with structural recursion for kernel evaluation. -/
def modPowLoop (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let half := modPowLoop a m fuel (e / 2)
    (half * half * (if e % 2 = 0 then 1 else a)) % m

def modPow (a m e : ℕ) : ℕ := modPowLoop a m (e.log2 + 1) e

private theorem modPowLoop_eq (a m fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPowLoop a m fuel e = a ^ e % m := by
  induction fuel generalizing e with
  | zero => have he : e = 0 := by simpa using h
            simp [he, modPowLoop]
  | succ fuel ih =>
    rw [pow_succ] at h
    rw [modPowLoop, ih _ (by omega)]
    have hod : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]
    rw [hod]
    have hmod := Nat.mod_modEq (a ^ (e / 2)) m
    calc
      _ = (a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2)) % m :=
        (hmod.mul hmod).mul (Nat.ModEq.refl _)
      _ = _ := by rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

theorem modPow_eq (a m e : ℕ) : modPow a m e = a ^ e % m :=
  modPowLoop_eq a m _ _ Nat.lt_log2_self

def trialDivisors : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def bannedList : List ℕ := [7, 17, 19, 67, 83, 331, 661]

lemma bannedList_eq : bannedList.toFinset = banned := by decide

/-- Every support prime passes the trial division and Fermat tests. -/
def screen (p : ℕ) : Bool :=
  !bannedList.contains p && trialDivisors.all (fun d => p == d || p % d != 0) &&
    modPow 2 p (p - 1) == 1 && modPow 3 p (p - 1) == 1

theorem screen_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hb : p ∉ banned) :
    screen p = true := by
  have aux (a : ℕ) (ha : 0 < a) (hap : a < p) : modPow a p (p-1) = 1 := by
    rw [modPow_eq]
    have hnd : ¬p ∣ a := fun h => (Nat.not_le_of_lt hap) (Nat.le_of_dvd ha h)
    have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp hc
    calc
      _ = 1 % p := h
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  have htrial (d : ℕ) (hd : d ∈ trialDivisors) : p = d ∨ p % d ≠ 0 := by
    have hd1 : d ≠ 1 := fun he => (by decide : 1 ∉ trialDivisors) (he ▸ hd)
    by_cases he : p = d
    · exact Or.inl he
    · exact Or.inr fun hz => (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz)).elim
        hd1 (fun h => he h.symm)
  have hn : p ∉ bannedList := by simpa [← bannedList_eq] using hb
  simpa [screen, hn, aux 2 (by omega) (by omega), aux 3 (by omega) h3] using htrial

structure Candidate where
  p : ℕ
  children : List ℕ
  cost : ℕ
  deriving Repr

/-- Enumerate the sublists with product at most the given bound. -/
def boundedSublists : List ℕ → ℕ → List (List ℕ)
  | [], b => if b = 0 then [] else [[]]
  | p::os, b =>
    if b = 0 then [] else
      boundedSublists os b ++ (boundedSublists os (b/p)).map (p :: ·)

private theorem list_prod_pos {xs : List ℕ} (h : ∀ p ∈ xs, 0 < p) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.mul_pos (h x List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem mem_boundedSublists {os cs : List ℕ} {b : ℕ}
    (h : cs.Sublist os) (hp : ∀ p ∈ os, 0 < p) (hb : cs.prod ≤ b) :
    cs ∈ boundedSublists os b := by
  have hz : b ≠ 0 := (lt_of_lt_of_le (list_prod_pos (fun q hq => hp q (h.subset hq))) hb).ne'
  induction h generalizing b with
  | slnil => simp [boundedSublists, hz]
  | cons p h ih =>
    rw [boundedSublists, if_neg hz]
    apply List.mem_append_left
    exact ih (fun q hq => hp q (List.mem_cons_of_mem p hq)) hb hz
  | cons_cons p h ih =>
    rw [boundedSublists, if_neg hz]
    apply List.mem_append_right
    apply List.mem_map.mpr
    have hpos : ∀ q ∈ _, 0 < q := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hle := (Nat.le_div_iff_mul_le (hp p List.mem_cons_self)).mpr
      (by simpa [List.prod_cons, Nat.mul_comm] using hb)
    exact ⟨_, ih hpos hle (lt_of_lt_of_le (list_prod_pos fun q hq => hpos q (h.subset hq)) hle).ne', rfl⟩

/-- The dyadic interval fixes the exponent of two once the odd part is given. -/
theorem band_channel_index {k b j : ℕ} (hb : 0 < b)
    (hlo : k + 1 < 2 ^ (j+1) * b) (hhi : 2 ^ (j+1) * b ≤ 2 * (k+1)) :
    ((k+1)/b).log2 = j := by
  have hhi' : 2 * (2 ^ j * b) ≤ 2 * (k + 1) := by
    rw [pow_succ] at hhi
    calc
      2 * (2 ^ j * b) = (2 ^ j * 2) * b := by ring
      _ ≤ 2 * (k + 1) := hhi
  have hleft : 2^j ≤ (k+1)/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hright := (Nat.div_lt_iff_lt_mul hb).mpr hlo
  have hpos : 0 < 2^j := by positivity
  exact (Nat.log2_eq_iff (by omega)).mpr ⟨hleft, hright⟩

def channel (k oddPart : ℕ) : ℕ :=
  2^(((k+1)/oddPart).log2+1) * oddPart - 1

/-- At most one shifted number in `(k, ceiling]` arises from each odd part. -/
def candidates (k ceiling : ℕ) (roots : List ℕ) (rem : ℕ) : List Candidate :=
  (boundedSublists roots ((ceiling + 1) / 2)).flatMap fun cs =>
    let product := cs.prod
    (List.range (rem + 1)).filterMap fun j =>
      let p := channel k (3 ^ j * product)
      if (k < p && p ≤ ceiling) && screen p then some ⟨p, cs, j⟩ else none

def Matches (c : Candidate) (p : ℕ) : Prop :=
  c.p = p ∧ c.children.toFinset = kids p ∧ c.cost = charge p

/-- Coverage also applies to a lookahead band with an earlier list of free children. -/
theorem actual_mem_candidates {P R : Finset ℕ} {b k ceiling p rem : ℕ} {roots : List ℕ}
    (H : Support b R P) (hp : p ∈ P) (hlo : k < p) (hhi : p ≤ ceiling)
    (hband : ceiling ≤ 2 * k + 1) (hcost : charge p ≤ rem) (hn : roots.Nodup)
    (hpos : ∀ q ∈ roots, 0 < q) (hchildren : kids p ⊆ roots.toFinset) :
    ∃ c ∈ candidates k ceiling roots rem, Matches c p := by
  obtain ⟨hp', hp3, hban⟩ := H.prime p hp
  let cs := roots.filter fun q => q ∈ kids p
  let a := (p+1).factorization 2
  let v := charge p
  have hcs : cs.toFinset = kids p := by
    ext q
    simp only [cs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hchildren h), h⟩⟩
  have ha : 0 < a := by
    apply Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p)
    rcases hp'.eq_two_or_odd with h | h <;> omega
  have hprod : p+1 = 2^a * 3^v * cs.prod := by
    rw [decompose p (H.noSquare p hp), ← hcs, List.prod_toFinset _ (hn.filter _)]
    simp [a, v, cs]
  have hpow : 2 ≤ 2^a * 3^v := by
    have h1 : 2 ^ 1 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    exact h1.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hprodle : cs.prod ≤ (ceiling+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hh := Nat.mul_le_mul_right cs.prod hpow
    rw [← hprod] at hh
    omega
  have hi : a-1+1 = a := by omega
  let oddPart := 3^v * cs.prod
  have hOdd : 0 < oddPart := Nat.mul_pos (pow_pos (by decide) _)
    (list_prod_pos fun q hq => hpos q (List.mem_filter.mp hq).1)
  have hform : p+1 = 2^a * oddPart := hprod.trans (Nat.mul_assoc ..)
  have hidx : ((k+1)/oddPart).log2 = a-1 := by
    apply band_channel_index hOdd
    · rw [hi, ← hform]; omega
    · rw [hi, ← hform]; omega
  have he : channel k oddPart = p := by
    unfold channel
    rw [hidx, hi, ← hform] <;> omega
  refine ⟨⟨p,cs,charge p⟩, ?_, rfl, hcs, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨cs, mem_boundedSublists List.filter_sublist hpos hprodle, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨v, List.mem_range.mpr (by omega), ?_⟩
  change (if (decide (k < channel k oddPart) && decide (channel k oddPart ≤ ceiling)) &&
      screen (channel k oddPart) then some (⟨channel k oddPart, cs, v⟩ : Candidate) else none) = _
  simp [he, hlo, hhi, screen_of_prime hp' hp3 hban, v]

lemma kids_in_free_frontier {P R : Finset ℕ} {b k p q : ℕ}
    (H : Support b R P) (hp : p ∈ P) (hlo : k < p) (hhi : p ≤ 2 * k)
    (hq : q ∈ kids p) : q ∈ frontier (pref P k) \ R := by
  have hqP := H.closed p hp hq
  obtain ⟨hqpr, hq3, _⟩ := H.prime q hqP
  obtain ⟨hppr, hp3, _⟩ := H.prime p hp
  have hsmall := two_mul_le hqpr (by omega) hppr (by omega) (kids_dvd hq)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hqP, by omega⟩, ?_⟩,
    fun hr => H.reserve q hr p hp (kids_dvd hq)⟩
  intro r hr hd
  obtain ⟨hrP, hrk⟩ := mem_filter.mp hr
  have h := H.unique p hp r hrP q hq hd
  omega

lemma charge_le_rem {P R W : Finset ℕ} {b p : ℕ} (H : Support b R P)
    (hW : W ⊆ P) (hp : p ∈ P) (hn : p ∉ W) : charge p ≤ b - used W := by
  have hle : used (insert p W) ≤ b :=
    (sum_le_sum_of_subset_of_nonneg (insert_subset hp hW) (fun _ _ _ => Nat.zero_le _)).trans
      H.budget
  rw [used, sum_insert hn] at hle
  change charge p + used W ≤ b at hle
  omega

def Tail := ℕ → ℕ → List ℕ → ℚ

structure Config where
  lo : ℚ
  hi : ℚ
  reserved : List ℕ
  tail : Tail

structure State where
  roots : List ℕ
  rem : ℕ
  mass : ℚ
  deriving Repr

/-- The executable state stores only free roots, residual cost and exact prefix mass. -/
structure Represents (b : ℕ) (R W : Finset ℕ) (s : State) : Prop where
  roots : s.roots.toFinset = frontier W \ R
  nodup : s.roots.Nodup
  rem : s.rem = b - used W
  mass : s.mass = weight W

def allowed (s : State) (c : Candidate) : Bool :=
  (c.cost ≤ s.rem) && c.children.all s.roots.contains

def bump (f : Config) (s : State) (c : Candidate) : State :=
  let retained := s.roots.filter fun q => !c.children.contains q
  let roots := if f.reserved.contains c.p then retained else c.p :: retained
  ⟨roots, s.rem - c.cost, s.mass * factor c.p⟩

/-- Enumerate compatible selections by skip/take, charging children at each take. -/
def pick (f : Config) (follow : State → Bool) : List Candidate → List ℕ → State → Bool
  | [], missing, s => if missing.isEmpty then follow s else true
  | c :: cs, missing, s =>
    pick f follow cs missing s &&
      (if allowed s c then
        let next := bump f s c
        if f.hi ≤ next.mass then true
        else pick f follow cs (missing.filter (· != c.p)) next
       else true)

def bad (f : Config) (t : ℕ) (s : State) : Bool :=
  (f.hi ≤ s.mass) || (s.mass * f.tail t s.rem s.roots < f.lo)

/-- True certifies that no supported forest follows the searched bands. -/
def replayFrom (f : Config) : ℕ → ℕ → State → Bool
  | 0, t, s => bad f t s
  | fuel + 1, t, s =>
    if bad f t s then true else
      let k := 2 ^ t
      pick f (replayFrom f fuel (t + 1)) (candidates k (2 * k) s.roots s.rem)
        (required.filter fun p => (k < p) && (p ≤ 2 * k)) s

def run (f : Config) (depth budget : ℕ) : Bool := replayFrom f depth 2 ⟨[], budget, 1⟩

lemma weight_mono {W Z : Finset ℕ} (h : W ⊆ Z) : weight W ≤ weight Z := by
  apply prod_le_prod_of_subset_of_one_le h
  · intro p _
    unfold factor
    positivity
  · intro p _ _
    unfold factor
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith

private theorem allowed_of_matches {P W : Finset ℕ} {s : State} {c : Candidate} {p b : ℕ}
    {f : Config} (H : Support b f.reserved.toFinset P) (hW : W ⊆ P)
    (hp : p ∈ P) (hnp : p ∉ W) (hs : Represents b f.reserved.toFinset W s)
    (hc : Matches c p) (hchild : kids p ⊆ W) : allowed s c = true := by
  rw [allowed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by rw [hc.2.2, hs.rem]; exact charge_le_rem H hW hp hnp, ?_⟩
  intro q hq
  have hqk : q ∈ kids p := hc.2.1 ▸ List.mem_toFinset.mpr hq
  rw [List.contains_eq_mem, decide_eq_true_eq, ← List.mem_toFinset, hs.roots]
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hchild hqk, ?_⟩,
    fun hR => H.reserve q hR p hp (kids_dvd hqk)⟩
  intro r hr hd
  exact hnp ((H.unique p hp r (hW hr) q hqk hd).symm ▸ hr)

private theorem bump_represents {P W : Finset ℕ} {s : State} {c : Candidate} {p b X : ℕ}
    {f : Config} (H : Support b f.reserved.toFinset P) (hW : W ⊆ pref P (2 * X))
    (hp : p ∈ P) (hpX : X < p) (hnp : p ∉ W)
    (hs : Represents b f.reserved.toFinset W s) (hc : Matches c p) :
    Represents b f.reserved.toFinset (insert p W) (bump f s c) := by
  have hsub : W ⊆ P := fun _ h => (mem_filter.mp (hW h)).1
  obtain ⟨hppr, hp3, _⟩ := H.prime p hp
  have hself : ¬ p ∣ p+1 := by
    intro hd
    have := two_mul_le hppr (by omega) hppr (by omega) hd
    omega
  have hprior : ∀ r ∈ W, ¬ p ∣ r+1 := by
    intro r hr hd
    have ⟨hrP, hrX⟩ := mem_filter.mp (hW hr)
    obtain ⟨hrpr, hr3, _⟩ := H.prime r hrP
    have := two_mul_le hppr (by omega) hrpr (by omega) hd
    omega
  have hfront : frontier (insert p W) = insert p (frontier W \ kids p) := by
    ext q
    simp only [frontier, mem_filter, mem_insert, mem_sdiff, forall_eq_or_imp]
    have hiff : q ∈ W → (q ∈ kids p ↔ q ∣ p+1) := by
      intro hq
      obtain ⟨hqpr, hq3, _⟩ := H.prime q (hsub hq)
      exact ⟨kids_dvd, mem_kids hqpr hq3⟩
    constructor
    · rintro ⟨rfl | hq, hnd, hnq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hq, hnq⟩, fun h => hnd ((hiff hq).mp h)⟩
    · rintro (rfl | ⟨⟨hq, hnq⟩, hnd⟩)
      · exact ⟨Or.inl rfl, hself, hprior⟩
      · exact ⟨Or.inr hq, fun h => hnd ((hiff hq).mpr h), hnq⟩
  let retained := s.roots.filter fun q => !c.children.contains q
  have hr (q : ℕ) : q ∈ retained ↔ q ∈ frontier W ∧ q ∉ f.reserved.toFinset ∧ q ∉ kids p := by
    have he : q ∈ s.roots ↔ q ∈ frontier W \ f.reserved.toFinset := by
      rw [← hs.roots, List.mem_toFinset]
    have hcc : q ∈ c.children ↔ q ∈ kids p := by rw [← hc.2.1, List.mem_toFinset]
    simp only [retained, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, he, hcc, mem_sdiff, and_assoc]
  have hnroot : p ∉ retained := fun h => hnp (mem_filter.mp (hr p |>.mp h).1).1
  have hn : retained.Nodup := hs.nodup.filter _
  have heq : (if f.reserved.contains p then retained else p :: retained).toFinset =
      frontier (insert p W) \ f.reserved.toFinset := by
    rw [hfront]
    ext q
    by_cases hpR : p ∈ f.reserved.toFinset
    · have hb : f.reserved.contains p = true := by simpa using hpR
      simp only [hb, if_true, List.mem_toFinset, hr, mem_sdiff, mem_insert]
      rw [List.mem_toFinset] at hpR
      aesop
    · have hb : f.reserved.contains p = false := by simpa using hpR
      simp only [hb, Bool.false_eq_true, if_false, List.mem_toFinset, List.mem_cons, hr,
        mem_sdiff, mem_insert]
      rw [List.mem_toFinset] at hpR
      aesop
  have hn' : (if f.reserved.contains p then retained else p :: retained).Nodup := by
    split
    · exact hn
    · exact List.nodup_cons.mpr ⟨hnroot, hn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [bump, hc.1] using heq
  · simpa only [bump, hc.1] using hn'
  · change s.rem - c.cost = b - used (insert p W)
    have he : used (insert p W) = charge p + used W := sum_insert hnp
    rw [hc.2.2, hs.rem, he]
    omega
  · change s.mass * factor c.p = weight (insert p W)
    have he : weight (insert p W) = factor p * weight W := prod_insert hnp
    rw [hc.1, hs.mass, he, mul_comm]

private theorem pick_complete {P : Finset ℕ} {b : ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) (X : ℕ) (hhi : weight (pref P (2*X)) < f.hi)
    (follow : State → Bool)
    (hfollow : ∀ s, Represents b f.reserved.toFinset (pref P (2*X)) s → follow s = false)
    (opts : List Candidate) :
    ∀ {W s missing}, pref P X ⊆ W → W ⊆ pref P (2*X) →
      Represents b f.reserved.toFinset W s →
      (∀ p ∈ missing, p ∈ pref P (2*X) ∧ p ∉ W) →
      (∀ p ∈ pref P (2*X), p ∉ W → ∃ c ∈ opts, Matches c p) →
      pick f follow opts missing s = false := by
  classical
  induction opts with
  | nil =>
    intro W s missing _ hW hs hm hcover
    have he : W = pref P (2*X) := by
      apply Subset.antisymm hW
      intro p hp
      by_contra hn
      obtain ⟨c, hc, _⟩ := hcover p hp hn
      exact List.not_mem_nil hc
    subst W
    cases missing with
    | nil => simpa only [pick, List.isEmpty_nil, if_true] using hfollow s hs
    | cons m ms => exact ((hm m List.mem_cons_self).2 (hm m List.mem_cons_self).1).elim
  | cons c cs ih =>
    intro W s missing hlo hW hs hm hcover
    by_cases h : ∃ p ∈ pref P (2*X), p ∉ W ∧ Matches c p
    · obtain ⟨p, hp, hnp, hc⟩ := h
      have hpP := (mem_filter.mp hp).1
      have hpX : X < p := by
        by_contra! hle
        exact hnp (hlo (mem_filter.mpr ⟨hpP, hle⟩))
      have hchild : kids p ⊆ W := by
        intro q hq
        exact hlo ((mem_filter.mp (mem_sdiff.mp
          (kids_in_free_frontier H hpP hpX (mem_filter.mp hp).2 hq)).1).1)
      have hallow := allowed_of_matches H (fun _ h => (mem_filter.mp (hW h)).1)
        hpP hnp hs hc hchild
      have hiW : insert p W ⊆ pref P (2*X) := insert_subset hp hW
      have hiL : pref P X ⊆ insert p W := hlo.trans (subset_insert _ _)
      have hnext := bump_represents H hW hpP hpX hnp hs hc
      have hlt : (bump f s c).mass < f.hi := by
        rw [hnext.mass]
        exact (weight_mono hiW).trans_lt hhi
      have hm' : ∀ q ∈ missing.filter (· != c.p), q ∈ pref P (2*X) ∧ q ∉ insert p W := by
        intro q hq
        obtain ⟨hq, hne⟩ := List.mem_filter.mp hq
        obtain ⟨hqB, hqW⟩ := hm q hq
        simp only [bne_iff_ne, hc.1] at hne
        exact ⟨hqB, fun h => (mem_insert.mp h).elim hne hqW⟩
      have hcover' : ∀ q ∈ pref P (2*X), q ∉ insert p W → ∃ d ∈ cs, Matches d q := by
        intro q hq hqi
        obtain ⟨d, hd, hdq⟩ := hcover q hq (fun h => hqi (mem_insert_of_mem h))
        rcases List.mem_cons.mp hd with rfl | hd
        · exact (hqi (mem_insert.mpr (Or.inl (hdq.1.symm.trans hc.1)))).elim
        · exact ⟨d, hd, hdq⟩
      have hind := ih hiL hiW hnext hm' hcover'
      simp only [pick, hallow, if_true, if_neg (not_le_of_gt hlt), hind, Bool.and_false]
    · have hcover' : ∀ p ∈ pref P (2*X), p ∉ W → ∃ d ∈ cs, Matches d p := by
        intro p hp hnp
        obtain ⟨d, hd, hdp⟩ := hcover p hp hnp
        rcases List.mem_cons.mp hd with rfl | hd
        · exact (h ⟨p, hp, hnp, hdp⟩).elim
        · exact ⟨d, hd, hdp⟩
      simp only [pick, ih hlo hW hs hm hcover', Bool.false_and]

/-- The supplied tail must reach the lower endpoint at each actual dyadic prefix. -/
def TailAdequate (f : Config) (b : ℕ) (P : Finset ℕ) : Prop :=
  ∀ t, 2 ≤ t → ∀ roots : List ℕ, roots.Nodup →
    roots.toFinset = frontier (pref P (2^t)) \ f.reserved.toFinset →
    f.lo ≤ weight (pref P (2^t)) * f.tail t (b - used (pref P (2^t))) roots

private theorem bad_false {P : Finset ℕ} {b t : ℕ} {f : Config} {s : State}
    (hhi : weight (pref P (2^t)) < f.hi) (htail : TailAdequate f b P) (ht : 2 ≤ t)
    (hs : Represents b f.reserved.toFinset (pref P (2^t)) s) : bad f t s = false := by
  have hlow := htail t ht s.roots hs.nodup hs.roots
  simp [bad, hs.mass, hs.rem, not_le_of_gt hhi, not_lt_of_ge hlow]

private theorem band_pick_complete {P : Finset ℕ} {b k : ℕ} {f : Config} {s : State}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : weight (pref P (2*k)) < f.hi) (hs : Represents b f.reserved.toFinset (pref P k) s)
    (follow : State → Bool)
    (hfollow : ∀ s', Represents b f.reserved.toFinset (pref P (2*k)) s' → follow s' = false) :
    pick f follow (candidates k (2*k) s.roots s.rem)
      (required.filter fun p => (k < p) && (p ≤ 2*k)) s = false := by
  refine pick_complete H k hhi follow hfollow _ (W := pref P k) (Subset.rfl) ?_ hs ?_ ?_
  · intro p hp
    obtain ⟨hp, hle⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by omega⟩
  · intro p hp
    obtain ⟨hp, hband⟩ := List.mem_filter.mp hp
    obtain ⟨hlo, hup⟩ := Bool.and_eq_true_iff.mp hband
    simp only [decide_eq_true_eq] at hlo hup
    exact ⟨mem_filter.mpr ⟨hreq p hp, hup⟩, fun hh =>
      (not_le_of_gt hlo) (mem_filter.mp hh).2⟩
  · intro p hp hnp
    obtain ⟨hpP, hup⟩ := mem_filter.mp hp
    have hlo : k < p := by
      by_contra! hle
      exact hnp (mem_filter.mpr ⟨hpP, hle⟩)
    have hpos : ∀ q ∈ s.roots, 0 < q := by
      intro q hq
      have hq' : q ∈ frontier (pref P k) \ f.reserved.toFinset :=
        hs.roots ▸ List.mem_toFinset.mpr hq
      exact (H.prime q (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hq').1).1).1).1.pos
    have hcost : charge p ≤ s.rem := by
      rw [hs.rem]
      exact charge_le_rem H (filter_subset _ _) hpP hnp
    have hchildren : kids p ⊆ s.roots.toFinset := by
      rw [hs.roots]
      exact fun _ h => kids_in_free_frontier H hpP hlo hup h
    exact actual_mem_candidates H hpP hlo hup (by omega) hcost hs.nodup hpos hchildren

theorem replay_complete {P : Finset ℕ} {b : ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : ∀ t, 2 ≤ t → weight (pref P (2^t)) < f.hi)
    (htail : TailAdequate f b P) (fuel t : ℕ) (ht : 2 ≤ t) (s : State)
    (hs : Represents b f.reserved.toFinset (pref P (2^t)) s) :
    replayFrom f fuel t s = false := by
  induction fuel generalizing t s with
  | zero => exact bad_false (hhi t ht) htail ht hs
  | succ fuel ih =>
    rw [replayFrom, bad_false (hhi t ht) htail ht hs]
    simp only [Bool.false_eq_true, if_false]
    have hpow : 2 ^ (t+1) = 2 * 2 ^ t := by rw [pow_succ, Nat.mul_comm]
    have hunext := hhi (t+1) (by omega)
    rw [hpow] at hunext
    apply band_pick_complete H hreq hunext hs
    intro s' hs'
    apply ih (t+1) (by omega) s'
    rwa [hpow]

lemma initial_represents {P : Finset ℕ} {b : ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) :
    Represents b f.reserved.toFinset (pref P (2^2)) ⟨[], b, 1⟩ := by
  have he : pref P (2^2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpP, hle⟩ := mem_filter.mp hp
    obtain ⟨hppr, hp3, _⟩ := H.prime p hpP
    have hn : ¬ Nat.Prime 4 := by decide
    have hp4 : p = 4 := by omega
    exact hn (hp4 ▸ hppr)
  rw [he]
  exact ⟨by simp [frontier], by simp, by simp [used], by simp [weight]⟩

theorem run_complete {P : Finset ℕ} {b : ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : ∀ t, 2 ≤ t → weight (pref P (2^t)) < f.hi)
    (htail : TailAdequate f b P) (depth : ℕ) : run f depth b = false :=
  replay_complete H hreq hhi htail depth 2 (by decide) _ (initial_represents H)

theorem impossible_of_run {P : Finset ℕ} {b depth : ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : ∀ t, 2 ≤ t → weight (pref P (2^t)) < f.hi)
    (htail : TailAdequate f b P) (hexhausted : run f depth b = true) : False := by
  rw [run_complete H hreq hhi htail depth] at hexhausted
  contradiction

end H3Band

/- Prefix path bound adapted from the checked exponent-five proof 049305f. -/
namespace ElevenBand
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound B_step B_anti one_add_le_B two_mul_le exists_child tail_bound prod_le_pow_of_card)

def pointWeight (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

def cap (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma one_le_cap {p : ℕ} (hp : 2 ≤ p) : 1 ≤ cap p :=
  le_trans (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (p : ℚ))) (one_add_le_B hp)

theorem prefix_remainder_le {P X O : Finset ℕ} {child lower leafLower : ℕ → ℕ}
    (hXP : X ⊆ P) (hP : ∀ p ∈ P, 2 ≤ p)
    (hstep : ∀ p ∈ P, child p ∈ P → 2 * child p ≤ p + 1)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, child p ∈ P → child p = child q → p = q)
    (hopen : ∀ p ∈ P \ X, child p ∈ X → child p ∈ O ∧ lower (child p) ≤ p)
    (hlower : ∀ q ∈ O, 2 ≤ lower q)
    (hleafLower : ∀ p ∈ P \ X, child p ∉ P → 2 ≤ leafLower p ∧ leafLower p ≤ p) :
    (∏ p ∈ P \ X, pointWeight p) ≤ (∏ q ∈ O, cap (lower q)) *
      ∏ p ∈ (P \ X).filter (fun p => child p ∉ P), cap (leafLower p) := by
  classical
  let Y := P \ X
  let A := Y.filter (fun p => child p ∈ X)
  let L := Y.filter (fun p => child p ∉ P)
  have hy : Y ⊆ P := sdiff_subset
  have hpath : (∏ p ∈ Y, pointWeight p) ≤ ∏ p ∈ Y.filter (fun p => child p ∉ Y), cap p :=
    path_bound child cap Y.card Y rfl
      (fun p hp => by have := hP p (hy hp); omega)
      (fun p hp hc => by have := hstep p (hy hp) (hy hc); have := hP p (hy hp); omega)
      (fun p hp q hq hc he => hinj p (hy hp) q (hy hq) (hy hc) he)
      (fun p hp => one_add_le_B (hP p (hy hp)))
      (fun p hp hc => B_step (hP (child p) (hy hc)) (hstep p (hy hp) (hy hc)))
  have hsplit : Y.filter (fun p => child p ∉ Y) = A ∪ L := by
    ext p
    simp only [A, L, mem_filter, mem_union, Y, mem_sdiff]
    by_cases hp : child p ∈ X
    · simp [hp, hXP hp]
    · simp [hp]
  have hdisj : Disjoint A L := by
    apply disjoint_left.mpr
    intro p hpA hpL
    exact (mem_filter.mp hpL).2 (hXP (mem_filter.mp hpA).2)
  have hA : ∏ p ∈ A, cap p ≤ ∏ q ∈ O, cap (lower q) := by
    have hsub : A.image child ⊆ O := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact (hopen p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
    calc
      (∏ p ∈ A, cap p) ≤ ∏ p ∈ A, cap (lower (child p)) := by
        apply prod_le_prod
        · exact fun p hp => (one_le_cap (hP p (hy (mem_filter.mp hp).1))).trans' (by norm_num)
        · intro p hp
          obtain ⟨ho, hlo⟩ := hopen p (mem_filter.mp hp).1 (mem_filter.mp hp).2
          exact B_anti (hlower _ ho) hlo
      _ = ∏ q ∈ A.image child, cap (lower q) := by
        symm
        apply prod_image
        intro p hp q hq he
        exact hinj p (hy (mem_filter.mp hp).1) q (hy (mem_filter.mp hq).1)
          (hXP (mem_filter.mp hp).2) he
      _ ≤ ∏ q ∈ O, cap (lower q) :=
        prod_le_prod_of_subset_of_one_le hsub
          (fun q hq => zero_le_one.trans (one_le_cap (hlower q (hsub hq))))
          (fun q hq _ => one_le_cap (hlower q hq))
  have hL : ∏ p ∈ L, cap p ≤ ∏ p ∈ L, cap (leafLower p) := by
    apply prod_le_prod
    · exact fun p hp => (one_le_cap (hP p (hy (mem_filter.mp hp).1))).trans' (by norm_num)
    · intro p hp
      exact B_anti (hleafLower p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
        (hleafLower p (mem_filter.mp hp).1 (mem_filter.mp hp).2).2
  rw [hsplit, prod_union hdisj] at hpath
  apply hpath.trans
  exact mul_le_mul hA hL
    (prod_nonneg (fun p hp => zero_le_one.trans (one_le_cap (hP p (hy (mem_filter.mp hp).1)))))
    (prod_nonneg (fun q hq => zero_le_one.trans (one_le_cap (hlower q hq))))



theorem mersenne_prod_le {M : Finset ℕ} {t : ℕ} (ht : 3 ≤ t)
    (hM : ∀ p ∈ M, 2^t+1 ≤ p ∧ ∃ k, p+1=2^k) :
    (∏ p ∈ M, cap p) ≤ (2:ℚ)^t / (2^t-2) := by
  let x := 2^t
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0<2) ht
  have hxQ : (8:ℚ) ≤ x := by exact_mod_cast hx
  have hh := tail_bound M.card M (2*x-1) rfl (by omega) (fun p hp => by
    obtain ⟨hle,k,hk⟩ := hM p hp
    have htk : t+1 ≤ k := by
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ t by omega)
      omega
    have he := Nat.pow_le_pow_right (by decide : 0<2) htk
    rw [pow_succ] at he
    change 2*2^t-1 ≤ p
    omega) (fun p hp q hq hlt => by
      obtain ⟨_,k,hk⟩ := hM p hp
      obtain ⟨_,j,hj⟩ := hM q hq
      have hkj : k+1 ≤ j := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ k by omega)
        omega
      have he := Nat.pow_le_pow_right (by decide : 0<2) hkj
      rw [pow_succ] at he
      omega)
  apply hh.trans
  have he : ((2*x-1 : ℕ):ℚ) = 2*(x:ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*x)]
    push_cast
    ring
  rw [he, show (2:ℚ)^t = (x:ℚ) by simp [x]]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end ElevenBand
/- Append after ElevenBand.Tail. Import Mathlib.NumberTheory.LucasLehmer if needed. -/
namespace ElevenBand

open Finset

def smallMersenneExponents : Finset ℕ := {5, 7, 13, 17, 19, 31, 61}

private def mersenneDivisor (k : ℕ) : ℕ :=
  match k with
  | 11 => 23
  | 23 => 47
  | 29 => 233
  | 37 => 223
  | 41 => 13367
  | 43 => 431
  | 47 => 2351
  | 53 => 6361
  | 59 => 179951
  | 67 => 193707721
  | 71 => 228479
  | 73 => 439
  | 79 => 2687
  | 83 => 167
  | _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallMersenneCheck :
    ∀ k ∈ range 84, k.Prime →
      k = 2 ∨ k = 3 ∨ k ∈ smallMersenneExponents ∨
        (1 < mersenneDivisor k ∧ mersenneDivisor k < mersenne k ∧
          mersenneDivisor k ∣ mersenne k) := by decide

theorem small_mersenne_exponent {k : ℕ} (hk : k < 84)
    (hp : (mersenne k).Prime) (h2 : k ≠ 2) (h3 : k ≠ 3) :
    k ∈ smallMersenneExponents := by
  have h := (smallMersenneCheck k (mem_range.mpr hk) hp.of_mersenne).resolve_left h2
  rcases h.resolve_left h3 with h | ⟨hd1, hdlt, hd⟩
  · exact h
  · exact False.elim ((hp.eq_one_or_self_of_dvd _ hd).elim
      (Nat.ne_of_gt hd1) (Nat.ne_of_lt hdlt))

def smallHighMersennes (t : ℕ) : Finset ℕ :=
  (smallMersenneExponents.filter fun k => t < k).image mersenne

def mersenneTail (t : ℕ) : ℚ :=
  (∏ p ∈ smallHighMersennes t, cap p) * ((2 : ℚ)^83 / (2^83-2))

theorem mersenne_screened_prod_le {M : Finset ℕ} {t : ℕ}
    (hM : ∀ p ∈ M, p.Prime ∧ 3 < p ∧ p ≠ 7 ∧ 2^t < p ∧ ∃ k, p+1=2^k) :
    (∏ p ∈ M, cap p) ≤ mersenneTail t := by
  let L := M.filter fun p => p ≤ 2^83
  let H := M \ L
  have hLM : L ⊆ M := filter_subset _ _
  have hL : L ⊆ smallHighMersennes t := by
    intro p hp
    obtain ⟨hpM, hp83⟩ := mem_filter.mp hp
    obtain ⟨hpPrime, hp3, hp7, htp, k, hk⟩ := hM p hpM
    have hpEq : p = mersenne k := by unfold mersenne; omega
    have hkt : t < k := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hk83 : k < 84 := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [show (2 : ℕ)^84 = 2 * 2^83 by decide] at hh
      have hc : 1 < (2 : ℕ)^83 := by decide
      omega
    have hk2 : k ≠ 2 := by
      intro h
      subst k
      norm_num at hk
      omega
    have hk3 : k ≠ 3 := by
      intro h
      subst k
      norm_num at hk
      omega
    have hpk : (mersenne k).Prime := hpEq ▸ hpPrime
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨small_mersenne_exponent hk83 hpk hk2 hk3, hkt⟩,
      hpEq.symm⟩
  have h2small : ∀ p ∈ smallHighMersennes t, 2 ≤ p := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    have hk2 : 2 ≤ k := by
      have h : ∀ j ∈ smallMersenneExponents, 2 ≤ j := by decide
      exact h _ (mem_filter.mp hk).1
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    unfold mersenne
    omega
  have hLs : (∏ p ∈ L, cap p) ≤ ∏ p ∈ smallHighMersennes t, cap p :=
    prod_le_prod_of_subset_of_one_le hL
      (fun p hp => zero_le_one.trans (one_le_cap (h2small p (hL hp))))
      (fun p hp _ => one_le_cap (h2small p hp))
  have hHs : (∏ p ∈ H, cap p) ≤ ((2 : ℚ)^83 / (2^83-2)) := by
    apply mersenne_prod_le (t := 83) (by decide)
    intro p hp
    obtain ⟨hpM, hpL⟩ := mem_sdiff.mp hp
    have hlt : 2^83 < p := lt_of_not_ge fun h => hpL (mem_filter.mpr ⟨hpM, h⟩)
    exact ⟨hlt, (hM p hpM).2.2.2.2⟩
  unfold mersenneTail
  calc
    (∏ p ∈ M, cap p) = (∏ p ∈ L, cap p) * ∏ p ∈ H, cap p := by
      rw [mul_comm]
      exact (prod_sdiff hLM).symm
    _ ≤ _ := mul_le_mul hLs hHs
      (prod_nonneg fun p hp => zero_le_one.trans (one_le_cap ((hM p (mem_sdiff.mp hp).1).1).two_le))
      (prod_nonneg fun p hp => zero_le_one.trans (one_le_cap (h2small p hp)))

end ElevenBand
/- Append to H3Band.lean. The scan keeps the same free children in all three bands. -/
namespace H3Band

open Finset

def lookaheadCandidates (X : ℕ) (roots : List ℕ) (rem : ℕ) : List Candidate :=
  candidates X (2 * X) roots rem ++
    (candidates (2 * X) (4 * X) roots rem ++ candidates (4 * X) (8 * X) roots rem)

def firstCandidate (accept : Candidate → Bool) (fallback : ℕ) : List Candidate → ℕ
  | [] => fallback
  | c :: cs =>
    let next := firstCandidate accept fallback cs
    if accept c then min c.p next else next

lemma firstCandidate_le_fallback (accept : Candidate → Bool) (fallback : ℕ)
    (cs : List Candidate) : firstCandidate accept fallback cs ≤ fallback := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [firstCandidate]
    split
    · exact (min_le_right _ _).trans ih
    · exact ih

lemma firstCandidate_le_match {accept : Candidate → Bool} {fallback : ℕ}
    {cs : List Candidate} {c : Candidate} (hc : c ∈ cs) (ha : accept c = true) :
    firstCandidate accept fallback cs ≤ c.p := by
  induction cs with
  | nil => simp at hc
  | cons q qs ih =>
    rw [firstCandidate]
    rcases List.mem_cons.mp hc with rfl | hq
    · rw [if_pos ha]
      exact min_le_left _ _
    · split
      · exact (min_le_right _ _).trans (ih hq)
      · exact ih hq

def parentLower (X q : ℕ) (cs : List Candidate) : ℕ :=
  max (X + 1)
    (min (firstCandidate (fun c => c.children.contains q) (8 * X + 1) cs)
      (2 * q * (X + 1) - 1))

def positiveLeafLower (X : ℕ) (cs : List Candidate) : ℕ :=
  max (X + 1)
    (firstCandidate (fun c => c.children.isEmpty && decide (0 < c.cost)) (8 * X + 1) cs)

lemma parentLower_ge (X q : ℕ) (cs : List Candidate) : X + 1 ≤ parentLower X q cs :=
  le_max_left _ _

lemma positiveLeafLower_ge (X : ℕ) (cs : List Candidate) :
    X + 1 ≤ positiveLeafLower X cs :=
  le_max_left _ _

/-- A child below the original cutoff is free even if its parent lies beyond the next band. -/
theorem lookahead_child_free {P R : Finset ℕ} {b X p q : ℕ}
    (H : Support b R P) (hp : p ∈ P) (hXp : X < p) (hq : q ∈ kids p) (hqX : q ≤ X) :
    q ∈ frontier (pref P X) \ R := by
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨H.closed p hp hq, hqX⟩, ?_⟩,
    fun hr => H.reserve q hr p hp (kids_dvd hq)⟩
  intro r hr hd
  obtain ⟨hrP, hrX⟩ := mem_filter.mp hr
  have h := H.unique p hp r hrP q hq hd
  omega

theorem lookahead_actual {P R : Finset ℕ} {b X p : ℕ} {roots : List ℕ}
    (H : Support b R P) (hp : p ∈ P) (hXp : X < p) (hp8 : p ≤ 8 * X)
    (hn : roots.Nodup) (hroots : roots.toFinset = frontier (pref P X) \ R)
    (hchildren : ∀ q ∈ kids p, q ≤ X) :
    ∃ c ∈ lookaheadCandidates X roots (b - used (pref P X)), Matches c p := by
  have hsub : kids p ⊆ roots.toFinset := by
    rw [hroots]
    exact fun q hq => lookahead_child_free H hp hXp hq (hchildren q hq)
  have hpos : ∀ q ∈ roots, 0 < q := by
    intro q hq
    have hq' := List.mem_toFinset.mpr hq
    rw [hroots] at hq'
    exact (H.prime q (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hq').1).1).1).1.pos
  have hcost := charge_le_rem H (filter_subset _ _ : pref P X ⊆ P) hp
    (fun h => Nat.not_lt_of_ge (mem_filter.mp h).2 hXp)
  unfold lookaheadCandidates
  by_cases hp2 : p ≤ 2 * X
  · obtain ⟨c, hc, hm⟩ := actual_mem_candidates H hp hXp hp2 (by omega)
      hcost hn hpos hsub
    exact ⟨c, List.mem_append_left _ hc, hm⟩
  by_cases hp4 : p ≤ 4 * X
  · obtain ⟨c, hc, hm⟩ := actual_mem_candidates H hp (show 2 * X < p by omega) hp4
      (by omega) hcost hn hpos hsub
    exact ⟨c, List.mem_append_right _ (List.mem_append_left _ hc), hm⟩
  · obtain ⟨c, hc, hm⟩ := actual_mem_candidates H hp (show 4 * X < p by omega) hp8
      (by omega) hcost hn hpos hsub
    exact ⟨c, List.mem_append_right _ (List.mem_append_right _ hc), hm⟩

/-- Two distinct children and the binary factor all divide the successor jointly. -/
theorem two_mul_children_dvd {P R : Finset ℕ} {b p q r : ℕ}
    (H : Support b R P) (hp : p ∈ P)
    (hq : q ∈ kids p) (hr : r ∈ kids p) (hqr : q ≠ r) : 2 * q * r ∣ p + 1 := by
  have hd2 : 2 ∣ p + 1 := by
    obtain ⟨hprime, hgt, _⟩ := H.prime p hp
    rcases hprime.eq_two_or_odd with h | h <;> omega
  have hpos : 0 < (p+1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd2
  obtain ⟨i, hi⟩ : ∃ i, (p+1).factorization 2 = i+1 :=
    ⟨(p+1).factorization 2 - 1, (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm⟩
  have hsub : ({q,r} : Finset ℕ) ⊆ kids p := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hq
    · exact hr
  have hqn : q ∉ ({r} : Finset ℕ) := by simpa using hqr
  have hprod : ∏ v ∈ ({q,r} : Finset ℕ), v = q*r := by
    rw [prod_insert hqn, prod_singleton]
  have hd : q*r ∣ ∏ v ∈ kids p, v := by
    rw [← hprod]
    exact prod_dvd_prod_of_subset _ _ _ hsub
  obtain ⟨d, hd⟩ := hd
  rw [decompose p (H.noSquare p hp), hi, pow_succ, hd]
  exact ⟨2^i * 3^charge p * d, by ring⟩

theorem lookahead_parent_le {P R : Finset ℕ} {b X p q : ℕ} {roots : List ℕ}
    (H : Support b R P) (hp : p ∈ P) (hXp : X < p)
    (hn : roots.Nodup) (hroots : roots.toFinset = frontier (pref P X) \ R)
    (hq : q ∈ kids p) (hqX : q ≤ X) :
    parentLower X q (lookaheadCandidates X roots (b - used (pref P X))) ≤ p := by
  unfold parentLower
  refine Nat.max_le_of_le_of_le (by omega) ?_
  by_cases hp8 : p ≤ 8 * X
  · by_cases hhigh : ∃ r ∈ kids p, X < r
    · obtain ⟨r, hr, hXr⟩ := hhigh
      have hd := two_mul_children_dvd H hp hq hr (by omega : q ≠ r)
      have hmul := (Nat.mul_le_mul_left (2*q) (show X+1 ≤ r by omega)).trans
        (Nat.le_of_dvd (Nat.succ_pos p) hd)
      exact (min_le_right _ _).trans (by omega)
    · have hlow : ∀ r ∈ kids p, r ≤ X := by
        intro r hr
        exact le_of_not_gt (fun h => hhigh ⟨r, hr, h⟩)
      obtain ⟨c, hc, hm⟩ := lookahead_actual H hp hXp hp8 hn hroots hlow
      have hmem : q ∈ c.children := by
        apply List.mem_toFinset.mp
        simpa only [hm.2.1] using hq
      have hf : (fun c : Candidate => c.children.contains q) c = true := List.contains_iff_mem.mpr hmem
      exact (min_le_left _ _).trans ((firstCandidate_le_match hc hf).trans (le_of_eq hm.1))
  · exact (min_le_left _ _).trans ((firstCandidate_le_fallback _ _ _).trans (by omega))

theorem lookahead_positive_leaf_le {P R : Finset ℕ} {b X p : ℕ} {roots : List ℕ}
    (H : Support b R P) (hp : p ∈ P) (hXp : X < p)
    (hn : roots.Nodup) (hroots : roots.toFinset = frontier (pref P X) \ R)
    (hleaf : kids p = ∅) (hcharge : 0 < charge p) :
    positiveLeafLower X (lookaheadCandidates X roots (b - used (pref P X))) ≤ p := by
  unfold positiveLeafLower
  refine Nat.max_le_of_le_of_le (by omega) ?_
  by_cases hp8 : p ≤ 8 * X
  · obtain ⟨c, hc, hm⟩ := lookahead_actual H hp hXp hp8 hn hroots (by simp [hleaf])
    have hnil : c.children = [] := (List.toFinset_eq_empty_iff _).mp (hm.2.1.trans hleaf)
    have hf : (fun c : Candidate => c.children.isEmpty && decide (0 < c.cost)) c = true := by
      simp [hnil, hm.2.2, hcharge]
    exact (firstCandidate_le_match hc hf).trans (le_of_eq hm.1)
  · exact (firstCandidate_le_fallback _ _ _).trans (by omega)

end H3Band
/- Append after H3Band.lean, PathCaps.inc, Mersenne.inc and Lookahead.inc. -/
namespace H3Band

open Finset
open ElevenBand (cap one_le_cap mersenneTail)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le exists_child)

/-- Bound the high continuation of each free root and each additional path. -/
def tail (t rem : ℕ) (roots : List ℕ) : ℚ :=
  let X := 2 ^ t
  let scan := lookaheadCandidates X roots rem
  (roots.map (fun q => cap (parentLower X q scan))).prod *
    (cap (positiveLeafLower X scan) ^ rem * mersenneTail t)

theorem weight_le_prefix_mul_tail {b : ℕ} {R P : Finset ℕ}
    (H : Support b R P) (t : ℕ) {roots : List ℕ} (hn : roots.Nodup)
    (hroots : roots.toFinset = frontier (pref P (2^t)) \ R) :
    weight P ≤ weight (pref P (2^t)) * tail t (b - used (pref P (2^t))) roots := by
  classical
  let X := (2 : ℕ)^t
  let W := pref P X
  let O := frontier W \ R
  let Y := P \ W
  let rem := b - used W
  let scan := lookaheadCandidates X roots rem
  let leafMin := positiveLeafLower X scan
  let leafLower (p : ℕ) := if 3 ∣ p+1 then leafMin else p
  have hWP : W ⊆ P := filter_subset _ _
  have hYP : Y ⊆ P := sdiff_subset
  have hhigh (p : ℕ) (hp : p ∈ Y) : X < p :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hYP hp,h⟩)
  have hX2 : 2 ≤ X+1 := by
    have h := Nat.two_pow_pos t
    change 0 < X at h
    omega
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have hchild (p : ℕ) (hn1 : g p ≠ 1) : g p ∈ kids p := by
    obtain ⟨hp,h2,h3⟩ := (hg p).2.2.1 hn1
    have h3' : g p ≠ 3 := by simpa using h3
    exact mem_kids hp (by have := hp.two_le; omega) (hg p).1
  have hgkids (p : ℕ) (hp : g p ∈ P) : g p ∈ kids p :=
    hchild p (by have := (H.prime _ hp).2.1; omega)
  have hstep (p : ℕ) (hp : p ∈ P) (hc : g p ∈ P) : 2 * g p ≤ p+1 :=
    two_mul_le (H.prime _ hc).1 (by have := (H.prime _ hc).2.1; omega)
      (H.prime _ hp).1 (by have := (H.prime _ hp).2.1; omega) (hg p).1
  have hinj (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P)
      (hc : g p ∈ P) (he : g p = g q) : p = q :=
    H.unique p hp q hq _ (hgkids p hc) (he ▸ (hg q).1)
  have hopen (p : ℕ) (hp : p ∈ Y) (hc : g p ∈ W) :
      g p ∈ O ∧ parentLower X (g p) scan ≤ p := by
    have hk := hgkids p (hWP hc)
    have hqX := (mem_filter.mp hc).2
    exact ⟨lookahead_child_free H (hYP hp) (hhigh p hp) hk hqX,
      lookahead_parent_le H (hYP hp) (hhigh p hp) hn hroots hk hqX⟩
  have hnoKids (p : ℕ) (hp : p ∈ P) (hout : g p ∉ P) : kids p = ∅ := by
    have hg1 : g p = 1 := by
      by_contra hn1
      exact hout (H.closed p hp (hchild p hn1))
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq3,hq'⟩ := mem_erase.mp hq
    obtain ⟨hq2,hqpf⟩ := mem_erase.mp hq'
    exact hq3 (mem_singleton.mp ((hg p).2.1 hg1 q
      (Nat.prime_of_mem_primeFactors hqpf) hq2 (kids_dvd hq)))
  have hleaf (p : ℕ) (hp : p ∈ Y) (hout : g p ∉ P) :
      2 ≤ leafLower p ∧ leafLower p ≤ p := by
    by_cases h3 : 3 ∣ p+1
    · have hpos : 0 < charge p := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) h3
      have hle := lookahead_positive_leaf_le H (hYP hp) (hhigh p hp) hn hroots
        (hnoKids p (hYP hp) hout) hpos
      exact ⟨by simpa [leafLower,h3,leafMin] using
          hX2.trans (positiveLeafLower_ge X scan),
        by simpa [leafLower,h3,leafMin] using hle⟩
    · exact ⟨by simpa [leafLower,h3] using (H.prime p (hYP hp)).1.two_le,
        by simp [leafLower,h3]⟩
  let L := Y.filter fun p => g p ∉ P
  let Z := L.filter fun p => 3 ∣ p+1
  let M := L.filter fun p => ¬ 3 ∣ p+1
  have hLsplit : L = Z ∪ M := by
    ext p
    simp only [Z,M,mem_union,mem_filter]
    tauto
  have hZM : Disjoint Z M := disjoint_left.mpr fun p hp hm =>
    (mem_filter.mp hm).2 (mem_filter.mp hp).2
  have hZP : Z ⊆ P := (filter_subset _ _).trans ((filter_subset _ _).trans hYP)
  have hWZ : Disjoint W Z := disjoint_left.mpr fun p hp hz =>
    (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hz).1).1).2 hp
  have hcost : used (W ∪ Z) ≤ b :=
    (sum_le_sum_of_subset_of_nonneg (union_subset hWP hZP) (fun _ _ _ => Nat.zero_le _)).trans
      H.budget
  rw [used,sum_union hWZ] at hcost
  change used W + used Z ≤ b at hcost
  have hcard : Z.card ≤ used Z := by
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ used Z := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp hp).2
  have hboundZ : (∏ p ∈ Z, cap (leafLower p)) ≤ cap leafMin ^ rem := by
    calc
      (∏ p ∈ Z, cap (leafLower p)) = cap leafMin ^ Z.card := by
        calc
          _ = ∏ _p ∈ Z, cap leafMin :=
            prod_congr rfl fun p hp => by simp [leafLower,(mem_filter.mp hp).2]
          _ = _ := by simp
      _ ≤ _ := pow_le_pow_right₀
        (one_le_cap (hX2.trans (positiveLeafLower_ge X scan))) (by dsimp [rem]; omega)
  have hboundM : (∏ p ∈ M, cap (leafLower p)) ≤ mersenneTail t := by
    have he : (∏ p ∈ M, cap (leafLower p)) = ∏ p ∈ M, cap p :=
      prod_congr rfl fun p hp => by simp [leafLower,(mem_filter.mp hp).2]
    rw [he]
    apply ElevenBand.mersenne_screened_prod_le
    intro p hp
    obtain ⟨hpL, hn3⟩ := mem_filter.mp hp
    obtain ⟨hpY, hno⟩ := mem_filter.mp hpL
    have hpP := hYP hpY
    obtain ⟨hpp, hp3, hbanned⟩ := H.prime p hpP
    have hp7 : p ≠ 7 := by
      intro h
      subst p
      exact hbanned (by decide)
    refine ⟨hpp,hp3,hp7,hhigh p hpY,(p+1).factorization 2,?_⟩
    have hzero : charge p = 0 := Nat.factorization_eq_zero_of_not_dvd hn3
    calc
      p+1 = 2 ^ (p+1).factorization 2 * 3 ^ charge p * ∏ q ∈ kids p, q :=
        decompose p (H.noSquare p hpP)
      _ = _ := by rw [hnoKids p hpP hno, hzero]; simp
  have hboundL : (∏ p ∈ L, cap (leafLower p)) ≤ cap leafMin ^ rem * mersenneTail t := by
    rw [hLsplit,prod_union hZM]
    apply mul_le_mul hboundZ hboundM
    · exact prod_nonneg fun p hp => zero_le_one.trans (one_le_cap
        (hleaf p (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp (mem_filter.mp hp).1).2).1)
    · exact pow_nonneg (zero_le_one.trans (one_le_cap
        (hX2.trans (positiveLeafLower_ge X scan)))) _
  have hboundO (q : ℕ) : 2 ≤ parentLower X q scan := hX2.trans (parentLower_ge X q scan)
  have hrem : (∏ p ∈ Y, factor p) ≤
      (∏ q ∈ O, cap (parentLower X q scan)) * ∏ p ∈ L, cap (leafLower p) :=
    ElevenBand.prefix_remainder_le hWP (fun p hp => (H.prime p hp).1.two_le)
      hstep hinj hopen (fun q _ => hboundO q) hleaf
  have htail : (∏ p ∈ Y, factor p) ≤ tail t rem roots := by
    refine hrem.trans ?_
    calc
      (∏ q ∈ O, cap (parentLower X q scan)) * ∏ p ∈ L, cap (leafLower p) ≤
          (∏ q ∈ O, cap (parentLower X q scan)) * (cap leafMin ^ rem * mersenneTail t) :=
        mul_le_mul_of_nonneg_left hboundL
          (prod_nonneg fun q _ => zero_le_one.trans (one_le_cap (hboundO q)))
      _ = tail t rem roots := by
        change _ = (roots.map (fun q => cap (parentLower X q scan))).prod *
          (cap leafMin ^ rem * mersenneTail t)
        rw [← List.prod_toFinset _ hn, hroots]
  change weight P ≤ weight W * tail t rem roots
  calc
    weight P = weight W * ∏ p ∈ Y, factor p := by
      unfold weight
      rw [mul_comm]
      exact (prod_sdiff hWP).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left htail
      (prod_nonneg fun p _ => by unfold factor; positivity)

theorem tail_adequate {b : ℕ} {P : Finset ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) (hf : f.tail = tail)
    (hlo : f.lo ≤ weight P) : TailAdequate f b P := by
  intro t _ roots hn hroots
  rw [hf]
  exact hlo.trans (weight_le_prefix_mul_tail H t hn hroots)

end H3Band


/- Normalize the exact H3 hypotheses to a restricted finite support. -/

-- The normalization is due to @studer (#35627) and @npnelson (#42323).
namespace H3Arithmetic

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow three_dvd_two_pow_add_one)

def banned : Finset ℕ := {7,17,19,67,83,331,661}

def upper : ℚ := 6561 / 4096

def lower : ℚ := upper / (1 + 1 / 2^256)

def mass (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

def used (P : Finset ℕ) : ℕ := ∑ p ∈ P, (p+1).factorization 3

structure Candidate (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ banned
  required : ∀ p ∈ ({5,11,23,31} : Finset ℕ), p ∈ P
  closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P
  noSquare : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q*q ∣ p+1
  unique : ∀ p ∈ P, ∀ r ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
    q ∣ p+1 → q ∣ r+1 → p = r
  budget : used P ≤ 7
  low : lower ≤ mass P
  high : mass P < upper

private theorem budget {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3) (ha : a % 2 = 1)
    (E : (2^a+1)*8192*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^8*(∏ p ∈ P, p)) :
    used P ≤ 7 := by
  have hp0 (p : ℕ) (h : p ∈ P) : p ≠ 0 := (hP p h).1.ne_zero
  have hq0 (p : ℕ) (_ : p ∈ P) : p+1 ≠ 0 := by omega
  have hz : ∑ p ∈ P, p.factorization 3 = 0 := sum_eq_zero (fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (hP p hp).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm))
  have h2 : (2^(a+1) : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬ 3 ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow hd))
  have h8192 : (8192 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hv := congrArg (fun m : ℕ => m.factorization 3) E
  change ((2^a+1)*8192*(∏ p ∈ P,(p+1)) : ℕ).factorization 3 =
    (2^(a+1)*3^8*(∏ p ∈ P,p) : ℕ).factorization 3 at hv
  rw [Nat.factorization_mul (by positivity : (2^a+1)*8192 ≠ (0 : ℕ))
      (prod_ne_zero_iff.mpr hq0),
    Nat.factorization_mul (by positivity : 2^(a+1)*3^8 ≠ (0 : ℕ))
      (prod_ne_zero_iff.mpr hp0),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul (by positivity : (2^a+1 : ℕ) ≠ 0) (by decide : (8192 : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (2^(a+1) : ℕ) ≠ 0) (by decide : (3^8 : ℕ) ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, h8192, h2, Nat.factorization_pow_self Nat.prime_three,
    Nat.factorization_prod_apply hp0, Nat.factorization_prod_apply hq0, hz] at hv
  have hv3 := Nat.prime_three.factorization_pos_of_dvd
    (by positivity : (2^a+1 : ℕ) ≠ 0) (three_dvd_two_pow_add_one ha)
  unfold used
  omega

private theorem abundance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (ha : 256 ≤ a)
    (E : (2^a+1)*8192*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^8*(∏ p ∈ P, p)) :
    lower ≤ mass P ∧ mass P < upper := by
  have hprod : (∏ p ∈ P, (p : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => by exact_mod_cast (hP p hp).ne_zero)
  have he : ((2:ℚ)^a+1)*8192*(∏ p ∈ P, ((p : ℚ)+1)) =
      2^(a+1)*3^8*(∏ p ∈ P, (p : ℚ)) := by
    have hc := congrArg (fun m : ℕ => (m : ℚ)) E
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using hc
  have hm : mass P = (∏ p ∈ P, ((p : ℚ)+1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← prod_div_distrib]
    unfold mass
    apply prod_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    field_simp
  have heq : mass P = upper * (2:ℚ)^a / ((2:ℚ)^a+1) := by
    rw [hm, div_eq_div_iff hprod (by positivity)]
    rw [pow_succ] at he
    unfold upper
    linear_combination (1/8192 : ℚ) * he
  have hpow : (2:ℚ)^256 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have hu : 0 < upper := by norm_num [upper]
  constructor
  · rw [heq, lower, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (1:ℚ) ≤ 2^a / 2^256 := (le_div_iff₀ (by positivity)).mpr (by simpa using hpow)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hu.le
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
    exact add_le_add_right h _
  · rw [heq, div_lt_iff₀ (by positivity)]
    rw [mul_add, mul_one]
    exact lt_add_of_pos_right _ hu

theorem candidate_of_unitary {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ho : padicValNat 2 n % 2 = 1)
    (h5 : 5 ∣ n) (h11 : 11 ∣ n) (h19 : ¬19 ∣ n) (h23 : 23 ∣ n) (h31 : 31 ∣ n)
    (ha : 256 ≤ padicValNat 2 n) : ∃ R, Candidate R := by
  let a := padicValNat 2 n
  let F : Finset ℕ := {7,17,67,83,331,661}
  let P : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ F
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((uniq r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p) at bal
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal
  have hf : F ⊆ P := E1052Strip.forced_fixed child seed
  have E : (2^a+1)*8192*(∏ p ∈ R,(p+1)) = 2^(a+1)*3^8*(∏ p ∈ R,p) :=
    E1052Strip.strip_eleven hf bal
  have np (p : ℕ) (hp : p ∈ R) : p ∈ n.primeFactors :=
    mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hp).1).1
  have nr (p : ℕ) (hp : p ∈ R) : p ≠ 3 :=
    fun h => (mem_filter.mp (mem_sdiff.mp hp).1).2 (mem_singleton.mpr h)
  have pr (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := hP p (mem_sdiff.mp hp).1
  have req (p : ℕ) (hp : p ∈ ({5,11,23,31} : Finset ℕ)) : p ∈ R := by
    have mem (q : ℕ) (hq : q.Prime) (hqd : q ∣ n) (h2 : q ≠ 2) (h3 : q ≠ 3)
        (hF : q ∉ F) : q ∈ R :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
        ⟨h2,Nat.mem_primeFactors.mpr ⟨hq,hqd,hn0⟩⟩,
        fun h => h3 (mem_singleton.mp h)⟩,hF⟩
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem 5 (by decide) h5 (by decide) (by decide) (by decide)
    · exact mem 11 (by decide) h11 (by decide) (by decide) (by decide)
    · exact mem 23 (by decide) h23 (by decide) (by decide) (by decide)
    · exact mem 31 (by decide) h31 (by decide) (by decide) (by decide)
  have hnine (p : ℕ) (hp : p ∈ R) : p ∉ banned := by
    intro hb
    have h : p ∈ F ∨ p = 19 := by
      simpa [banned,F,or_assoc,or_left_comm,or_comm] using hb
    exact h.elim (mem_sdiff.mp hp).2 (fun h =>
      h19 (h ▸ Nat.dvd_of_mem_primeFactors (np p hp)))
  obtain ⟨step,_,fresh,_,_,square,_,_⟩ :=
    facts pr (prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have hab := abundance (fun p hp => (pr p hp).1) ha E
  refine ⟨R,⟨?_,req,?_,?_,?_,budget (fun p hp => ⟨(pr p hp).1,nr p hp⟩) ho E,hab.1,hab.2⟩⟩
  · intro p hp
    have hprime := pr p hp
    have hlo := hprime.1.two_le
    have h2 := hprime.2
    have h3 := nr p hp
    exact ⟨hprime.1, by omega, hnine p hp⟩
  · intro p hp q hq h2 h3 hd
    exact step q hq h2 (fun h => h3 (mem_singleton.mp h)) p hp hd
  · intro p hp q hq h2 h3
    exact square q hq h2 (fun h => h3 (mem_singleton.mp h)) p hp
  · intro p hp r hr q hq h2 h3 hdp hdr
    exact fresh q hq h2 (fun h => h3 (mem_singleton.mp h)) p hp r hr hdp hdr

theorem solve_of_no_candidate (empty : ∀ R, ¬ Candidate R) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H3 := by
  refine ⟨255, ?_⟩
  intro n hn uniq he ho h5 h11 h19 h23 h31
  by_contra! hb
  obtain ⟨R,hR⟩ := candidate_of_unitary hn uniq he ho h5 h11 h19 h23 h31 (by omega)
  exact empty R hR

end H3Arithmetic

namespace H3Band

open Finset

/-- Materialize one band only, so checkpoints can be checked in small blocks. -/
def selections (f : Config) : List Candidate → List ℕ → State → List State
  | [], missing, s => if missing.isEmpty then [s] else []
  | c :: cs, missing, s =>
    selections f cs missing s ++
      (if allowed s c then
        let next := bump f s c
        if f.hi ≤ next.mass then []
        else selections f cs (missing.filter (· != c.p)) next
       else [])

private theorem all_selections (f : Config) (follow : State → Bool) (opts : List Candidate)
    (missing : List ℕ) (s : State) :
    (selections f opts missing s).all follow = pick f follow opts missing s := by
  induction opts generalizing missing s with
  | nil => by_cases h : missing.isEmpty <;> simp [selections, pick, h]
  | cons c cs ih =>
    by_cases h : allowed s c
    · by_cases hh : f.hi ≤ (bump f s c).mass <;> simp [selections, pick, h, hh, ih]
    · simp [selections, pick, h, ih]

private def insertRoot (p : ℕ) : List ℕ → List ℕ
  | [] => [p]
  | q :: qs => if p ≤ q then p :: q :: qs else q :: insertRoot p qs

private theorem insertRoot_perm (p : ℕ) (roots : List ℕ) :
    List.Perm (insertRoot p roots) (p :: roots) := by
  induction roots with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    rw [insertRoot]
    split
    · exact List.Perm.refl _
    · exact (ih.cons q).trans (List.Perm.swap p q qs)

/-- Structural insertion sort avoids well-founded reduction in the kernel. -/
private def sortRoots : List ℕ → List ℕ
  | [] => []
  | p :: roots => insertRoot p (sortRoots roots)

private theorem sortRoots_perm (roots : List ℕ) :
    List.Perm (sortRoots roots) roots := by
  induction roots with
  | nil => exact List.Perm.refl _
  | cons p roots ih =>
    exact (insertRoot_perm p (sortRoots roots)).trans (ih.cons p)

def canonical (s : State) : State := { s with roots := sortRoots s.roots }

lemma canonical_represents {b : ℕ} {R W : Finset ℕ} {s : State} (hs : Represents b R W s) :
    Represents b R W (canonical s) := by
  have hperm := sortRoots_perm s.roots
  refine ⟨?_, hperm.nodup_iff.mpr hs.nodup, hs.rem, hs.mass⟩
  change (sortRoots s.roots).toFinset = frontier W \ R
  rw [← hs.roots]
  ext q
  simpa only [List.mem_toFinset] using hperm.mem_iff (a := q)

/-- Canonical next states that survive their tail and upper-endpoint checks. -/
def advance (f : Config) (t : ℕ) (s : State) : List State :=
  let k := 2 ^ t
  ((selections f (candidates k (2*k) s.roots s.rem)
      (required.filter fun p => (k < p) && (p ≤ 2*k)) s).map canonical).filter
      fun s' => !bad f (t+1) s'

theorem advance_complete {P : Finset ℕ} {b t : ℕ} {f : Config} {s : State}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : weight (pref P (2^(t+1))) < f.hi) (ht : 2 ≤ t)
    (htail : TailAdequate f b P)
    (hs : Represents b f.reserved.toFinset (pref P (2^t)) s) :
    ∃ s' ∈ advance f t s, Represents b f.reserved.toFinset (pref P (2^(t+1))) s' := by
  classical
  let k := 2^t
  let opts := candidates k (2*k) s.roots s.rem
  let wanted := required.filter fun p => (k < p) && (p ≤ 2*k)
  let follow (s' : State) := decide (¬Represents b f.reserved.toFinset (pref P (2*k)) s')
  have hpow : 2 ^ (t+1) = 2 * k := by simp [k, pow_succ, Nat.mul_comm]
  have hhi' := hpow ▸ hhi
  have hpick : pick f follow opts wanted s = false := by
    apply band_pick_complete H hreq hhi' hs
    intro s' hs'
    simp [follow, hs']
  have hex : ∃ s' ∈ selections f opts wanted s,
      Represents b f.reserved.toFinset (pref P (2*k)) s' := by
    by_contra! hnone
    have hall : (selections f opts wanted s).all follow = true := by
      apply List.all_eq_true.mpr
      intro s' hm
      simpa only [follow, decide_eq_true_eq] using hnone s' hm
    rw [all_selections, hpick] at hall
    contradiction
  obtain ⟨s', hm, hs'⟩ := hex
  have hc : Represents b f.reserved.toFinset (pref P (2^(t+1))) (canonical s') := by
    rw [hpow]
    exact canonical_represents hs'
  refine ⟨canonical s', List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s', hm, rfl⟩, ?_⟩, hc⟩
  simp [bad_false hhi htail (by omega) hc]

/-- A certified stage can be split into arbitrary batches of source states. -/
theorem checkpoint_step {P : Finset ℕ} {b t : ℕ} {f : Config} {before after : List State}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : weight (pref P (2^(t+1))) < f.hi) (ht : 2 ≤ t) (htail : TailAdequate f b P)
    (hin : ∃ s ∈ before, Represents b f.reserved.toFinset (pref P (2^t)) s)
    (hcover : ∀ s ∈ before, ∀ s' ∈ advance f t s, s' ∈ after) :
    ∃ s' ∈ after, Represents b f.reserved.toFinset (pref P (2^(t+1))) s' := by
  obtain ⟨s, hm, hs⟩ := hin
  obtain ⟨s', hm', hs'⟩ := advance_complete H hreq hhi ht htail hs
  exact ⟨s', hcover s hm s' hm', hs'⟩


deriving instance DecidableEq for State

/-- Compare only the computational fields, including the normalized rational pair. -/
def sameState (s u : State) : Bool :=
  (s.roots == u.roots) && ((s.rem == u.rem) &&
    ((s.mass.num == u.mass.num) && (s.mass.den == u.mass.den)))

theorem sameState_true {s u : State} : sameState s u = true ↔ s = u := by
  constructor
  · cases s with
    | mk roots rem mass =>
      cases u with
      | mk otherRoots otherRem otherMass =>
        simp only [sameState, Bool.and_eq_true_iff, beq_iff_eq]
        rintro ⟨hRoots, hRem, hNum, hDen⟩
        have hMass := Rat.ext hNum hDen
        cases hRoots
        cases hRem
        cases hMass
        rfl
  · rintro rfl
    simp [sameState]

def containsState (states : List State) (s : State) : Bool :=
  states.any (sameState s)

@[simp] theorem containsState_true {states : List State} {s : State} :
    containsState states s = true ↔ s ∈ states := by
  rw [containsState, List.any_eq_true]
  simp only [sameState_true]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- Check a finite batch by comparing each survivor to its next checkpoint. -/
def checkpointCover (f : Config) (t : ℕ) (before after : List State) : Bool :=
  before.all fun s => (advance f t s).all (containsState after)

theorem checkpointCover_spec {f : Config} {t : ℕ} {before after : List State} :
    checkpointCover f t before after = true ↔ ∀ s ∈ before, ∀ s' ∈ advance f t s, s' ∈ after := by
  simp [checkpointCover]

theorem checkpointCover_append (f : Config) (t : ℕ) (left right after : List State) :
    checkpointCover f t (left ++ right) after =
      (checkpointCover f t left after && checkpointCover f t right after) := by
  simp [checkpointCover, List.all_append]

end H3Band

namespace H3Band

open Finset

/-- Follow a short interval between materialized checkpoints. -/
def advanceMany (f : Config) : ℕ → ℕ → State → List State
  | 0, _, s => [s]
  | depth + 1, t, s => (advance f t s).flatMap (advanceMany f depth (t+1))

theorem advanceMany_complete {P : Finset ℕ} {b : ℕ} {f : Config}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : ∀ t, 2 ≤ t → weight (pref P (2^t)) < f.hi)
    (htail : TailAdequate f b P) (depth t : ℕ) (ht : 2 ≤ t) {s : State}
    (hs : Represents b f.reserved.toFinset (pref P (2^t)) s) :
    ∃ s' ∈ advanceMany f depth t s, Represents b f.reserved.toFinset (pref P (2^(t+depth))) s' := by
  induction depth generalizing t s with
  | zero => exact ⟨s, by simp [advanceMany], by simpa using hs⟩
  | succ depth ih =>
    obtain ⟨u, hu, huRep⟩ := advance_complete H hreq (hhi (t+1) (by omega)) ht htail hs
    have hrest : ∃ v ∈ advanceMany f depth (t+1) u,
        Represents b f.reserved.toFinset (pref P (2^(t+1+depth))) v := by
      apply ih (t+1) (by omega)
      exact huRep
    obtain ⟨v, hv, hvRep⟩ := hrest
    refine ⟨v, List.mem_flatMap.mpr ⟨u, hu, hv⟩, ?_⟩
    rwa [show t + (depth+1) = t+1+depth by omega]

def checkpointCoverMany (f : Config) (depth t : ℕ) (before after : List State) : Bool :=
  before.all fun s => (advanceMany f depth t s).all (containsState after)

theorem checkpointCoverMany_append (f : Config) (depth t : ℕ) (left right after : List State) :
    checkpointCoverMany f depth t (left ++ right) after =
      (checkpointCoverMany f depth t left after && checkpointCoverMany f depth t right after) := by
  simp [checkpointCoverMany, List.all_append]


/-- Combine verified checkpoint batches without simplifying concrete states. -/
theorem checkpointCoverMany_join {f : Config} {depth t : ℕ} {left right after : List State}
    (hleft : checkpointCoverMany f depth t left after = true)
    (hright : checkpointCoverMany f depth t right after = true) :
    checkpointCoverMany f depth t (left ++ right) after = true := by
  simp only [checkpointCoverMany_append, hleft, hright, Bool.true_and]

theorem checkpoint_stepMany {P : Finset ℕ} {b depth t : ℕ} {f : Config} {before after : List State}
    (H : Support b f.reserved.toFinset P) (hreq : ∀ p ∈ required, p ∈ P)
    (hhi : ∀ t, 2 ≤ t → weight (pref P (2^t)) < f.hi) (ht : 2 ≤ t) (htail : TailAdequate f b P)
    (hin : ∃ s ∈ before, Represents b f.reserved.toFinset (pref P (2^t)) s)
    (hcover : checkpointCoverMany f depth t before after = true) :
    ∃ s' ∈ after, Represents b f.reserved.toFinset (pref P (2^(t+depth))) s' := by
  obtain ⟨s, hm, hs⟩ := hin
  obtain ⟨s', hm', hs'⟩ := advanceMany_complete H hreq hhi htail depth t ht hs
  rw [checkpointCoverMany] at hcover
  have hlocal := List.all_eq_true.mp hcover s hm
  exact ⟨s', containsState_true.mp (List.all_eq_true.mp hlocal s' hm'), hs'⟩

end H3Band

namespace H3Assembly

open Finset

private def config : H3Band.Config :=
  ⟨H3Arithmetic.lower, H3Arithmetic.upper, [], H3Band.tail⟩

private theorem support {R : Finset ℕ} (h : H3Arithmetic.Candidate R) :
    H3Band.Support 7 config.reserved.toFinset R := by
  have props (p q : ℕ) (hq : q ∈ H3Band.kids p) :
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    obtain ⟨h3,hq⟩ := mem_erase.mp hq
    obtain ⟨h2,hq⟩ := mem_erase.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hq,h2,h3⟩
  refine ⟨h.primes,?_,?_,?_,h.budget,?_⟩
  · intro p hp q hq
    obtain ⟨hqP,h2,h3⟩ := props p q hq
    exact h.closed p hp q hqP h2 h3 (H3Band.kids_dvd hq)
  · intro p hp q hq
    obtain ⟨hqP,h2,h3⟩ := props p q hq
    exact h.noSquare p hp q hqP h2 h3
  · intro p hp r hr q hq hdr
    obtain ⟨hqP,h2,h3⟩ := props p q hq
    exact h.unique p hp r hr q hqP h2 h3 (H3Band.kids_dvd hq) hdr
  · simp [config]

private theorem required {R : Finset ℕ} (h : H3Arithmetic.Candidate R) :
    ∀ p ∈ H3Band.required, p ∈ R := by
  intro p hp
  apply h.required
  simpa [H3Band.required] using hp

private theorem strict_upper {R : Finset ℕ} (h : H3Arithmetic.Candidate R) :
    ∀ t, 2 ≤ t → H3Band.weight (H3Band.pref R (2^t)) < config.hi := by
  intro t _
  exact (H3Band.weight_mono (filter_subset _ _)).trans_lt h.high

private theorem adequate {R : Finset ℕ} (h : H3Arithmetic.Candidate R) :
    H3Band.TailAdequate config 7 R := by
  intro t ht roots hn hr
  exact h.low.trans (H3Band.weight_le_prefix_mul_tail (support h) t hn hr)

private def recordedState (roots : List ℕ) (twos threes : ℕ) : H3Band.State :=
  ⟨roots.filter (fun p => !([] : List ℕ).contains p), 7 - threes,
    _root_.mkRat (2 ^ twos * 3 ^ threes) roots.prod⟩

private def checkpoint2_0 : List H3Band.State := [
  recordedState [] 0 0
]

private def checkpoint2 : List H3Band.State := checkpoint2_0

private def checkpoint8_0 : List H3Band.State := [
  recordedState [23, 29, 31, 43, 47, 127] 25 5,
  recordedState [23, 29, 31, 43, 47, 127, 191] 31 6,
  recordedState [23, 29, 43, 47, 61] 19 5,
  recordedState [23, 29, 43, 47, 61, 71] 22 7,
  recordedState [23, 29, 43, 47, 61, 71, 127] 29 7,
  recordedState [23, 29, 43, 47, 61, 127] 26 5,
  recordedState [23, 29, 43, 47, 61, 127, 191] 32 6,
  recordedState [23, 29, 43, 47, 61, 191] 25 6
]

private def checkpoint8_1 : List H3Band.State := [
  recordedState [23, 29, 43, 61, 71, 127] 25 6,
  recordedState [23, 31, 43, 47, 71, 127, 157] 32 6,
  recordedState [23, 43, 47, 53, 61, 127, 157] 31 7,
  recordedState [23, 43, 47, 59, 61, 127] 27 5,
  recordedState [23, 43, 47, 59, 61, 127, 191] 33 6,
  recordedState [23, 43, 47, 61, 71, 79, 127] 32 6,
  recordedState [23, 43, 47, 61, 71, 127, 157] 33 6,
  recordedState [23, 43, 47, 61, 71, 127, 157, 191] 39 7
]

private def checkpoint8_2 : List H3Band.State := [
  recordedState [23, 43, 47, 61, 71, 157] 26 6,
  recordedState [23, 43, 47, 61, 79, 127, 191] 35 5,
  recordedState [23, 43, 47, 61, 127, 157] 30 4,
  recordedState [23, 43, 47, 61, 127, 157, 191] 36 5,
  recordedState [23, 43, 47, 61, 127, 157, 211] 33 7,
  recordedState [23, 43, 47, 61, 127, 173] 27 6,
  recordedState [23, 43, 47, 61, 127, 173, 191] 33 7,
  recordedState [23, 43, 47, 61, 173] 20 6
]

private def checkpoint8_3 : List H3Band.State := [
  recordedState [29, 31, 43, 47, 127, 137] 26 6,
  recordedState [29, 43, 47, 61, 127, 137] 27 6,
  recordedState [29, 43, 47, 61, 127, 137, 191] 33 7,
  recordedState [29, 43, 47, 61, 137] 20 6,
  recordedState [43, 47, 59, 61, 127, 137] 28 6,
  recordedState [43, 47, 61, 71, 127, 137, 157] 34 7,
  recordedState [43, 47, 61, 79, 127, 137, 191] 36 6,
  recordedState [43, 47, 61, 127, 137, 157] 31 5
]

private def checkpoint8_4 : List H3Band.State := [
  recordedState [43, 47, 61, 127, 137, 157, 191] 37 6,
  recordedState [43, 47, 61, 127, 137, 173] 28 7
]

private def checkpoint8 : List H3Band.State := checkpoint8_0 ++ (checkpoint8_1 ++ (checkpoint8_2 ++ (checkpoint8_3 ++ (checkpoint8_4))))

private def checkpoint12_0 : List H3Band.State := [
  recordedState [29, 43, 127, 283, 367, 487, 751] 42 7,
  recordedState [29, 43, 127, 283, 487, 733, 751] 43 7,
  recordedState [43, 47, 127, 283, 367, 463, 487] 42 7,
  recordedState [43, 61, 127, 283, 463, 733, 751] 44 7,
  recordedState [43, 127, 283, 367, 463, 751, 1951] 48 7
]

private def checkpoint12 : List H3Band.State := checkpoint12_0

private def checkpoint18_0 : List H3Band.State := [
  recordedState [29, 127, 283, 733, 751, 5503, 15583, 16381, 131071] 86 7,
  recordedState [29, 127, 733, 6007, 15583, 16381, 24337] 66 7,
  recordedState [29, 127, 733, 6007, 15583, 16381, 24337, 131071] 83 7,
  recordedState [29, 283, 733, 5503, 15583, 16381, 131071, 190753] 87 7,
  recordedState [29, 733, 751, 5503, 15583, 16381, 71881] 70 7,
  recordedState [29, 733, 751, 5503, 15583, 16381, 71881, 131071] 87 7,
  recordedState [43, 61, 127, 283, 463, 733, 6007, 16381] 61 7,
  recordedState [43, 61, 733, 6007, 59263, 71881, 131071, 262111] 90 7
]

private def checkpoint18_1 : List H3Band.State := [
  recordedState [43, 127, 283, 463, 733, 6007, 31231, 131071, 262111] 91 7,
  recordedState [43, 127, 283, 733, 6007, 8191, 31231, 59263] 76 7,
  recordedState [43, 127, 283, 733, 6007, 8191, 31231, 59263, 131071] 93 7,
  recordedState [43, 127, 283, 733, 6007, 16381, 225943] 64 7,
  recordedState [43, 127, 283, 733, 6007, 31231, 59263, 131071, 262111] 98 7,
  recordedState [43, 127, 283, 733, 6007, 31231, 59263, 262111] 81 7,
  recordedState [43, 283, 463, 733, 6007, 8191, 15493] 61 7,
  recordedState [43, 463, 733, 6007, 8191, 31231, 71881, 131071] 87 7
]

private def checkpoint18_2 : List H3Band.State := [
  recordedState [43, 463, 733, 6007, 31231, 71881, 131071, 262111] 92 7,
  recordedState [43, 463, 733, 6007, 31231, 71881, 262111] 75 7,
  recordedState [43, 733, 6007, 8191, 31231, 59263, 71881] 77 7,
  recordedState [43, 733, 6007, 31231, 59263, 71881, 262111] 82 7,
  recordedState [61, 127, 283, 463, 733, 5503, 6007] 54 7,
  recordedState [61, 127, 283, 463, 733, 5503, 6007, 131071] 71 7,
  recordedState [61, 127, 283, 463, 6007, 16381, 252151] 64 7,
  recordedState [61, 127, 283, 733, 751, 5503, 59263, 131071, 262111] 93 7
]

private def checkpoint18_3 : List H3Band.State := [
  recordedState [61, 127, 463, 733, 6007, 8191, 24337, 131071] 78 7,
  recordedState [61, 127, 463, 733, 6007, 8191, 48673] 62 7,
  recordedState [61, 127, 463, 733, 6007, 24337, 131071, 262111] 83 7,
  recordedState [61, 127, 463, 733, 6007, 24337, 262111] 66 7,
  recordedState [61, 127, 463, 733, 6007, 48673, 262111] 67 7,
  recordedState [61, 127, 733, 6007, 8191, 24337, 59263] 68 7,
  recordedState [61, 127, 733, 6007, 8191, 24337, 59263, 131071] 85 7,
  recordedState [61, 127, 733, 6007, 24337, 59263, 262111] 73 7
]

private def checkpoint18_4 : List H3Band.State := [
  recordedState [61, 283, 733, 5503, 8191, 59263, 131071, 190753] 89 7,
  recordedState [61, 283, 733, 5503, 59263, 131071, 190753, 262111] 94 7,
  recordedState [61, 733, 751, 5503, 8191, 59263, 71881, 131071] 89 7,
  recordedState [61, 733, 751, 5503, 59263, 71881, 131071, 262111] 94 7,
  recordedState [61, 733, 751, 5503, 59263, 71881, 262111] 77 7,
  recordedState [127, 283, 463, 733, 751, 5503, 8191, 31231] 73 7,
  recordedState [127, 283, 463, 733, 751, 5503, 8191, 31231, 131071] 90 7,
  recordedState [127, 283, 463, 733, 751, 5503, 31231, 131071, 262111] 95 7
]

private def checkpoint18_5 : List H3Band.State := [
  recordedState [127, 283, 463, 733, 751, 5503, 31231, 262111] 78 7,
  recordedState [127, 283, 463, 733, 6007, 8191, 20983, 131071] 80 7,
  recordedState [127, 283, 463, 733, 6007, 8191, 131071, 167863] 83 7,
  recordedState [127, 283, 463, 733, 6007, 8191, 167863] 66 7,
  recordedState [127, 283, 463, 733, 6007, 20983, 131071, 262111] 85 7,
  recordedState [127, 283, 463, 733, 6007, 20983, 262111] 68 7,
  recordedState [127, 283, 463, 733, 6007, 131071, 167863, 262111] 88 7,
  recordedState [127, 283, 463, 733, 6007, 167863, 262111] 71 7
]

private def checkpoint18_6 : List H3Band.State := [
  recordedState [127, 283, 487, 733, 751, 9973, 131071, 262111] 81 7,
  recordedState [127, 283, 733, 751, 4987, 15583, 16381] 64 7,
  recordedState [127, 283, 733, 751, 4987, 15583, 16381, 131071] 81 7,
  recordedState [127, 283, 733, 751, 5503, 8191, 31231, 59263] 80 7,
  recordedState [127, 283, 733, 751, 5503, 31231, 59263, 262111] 85 7,
  recordedState [127, 283, 733, 5503, 6007, 225943] 57 7,
  recordedState [127, 283, 733, 5503, 8191, 59263, 91621, 131071] 89 7,
  recordedState [127, 283, 733, 5503, 59263, 91621, 131071, 262111] 94 7
]

private def checkpoint18_7 : List H3Band.State := [
  recordedState [127, 283, 733, 5503, 59263, 91621, 262111] 77 7,
  recordedState [127, 283, 733, 6007, 8191, 20983, 59263] 70 7,
  recordedState [127, 283, 751, 5503, 15583, 16381, 85027, 131071] 88 7,
  recordedState [127, 283, 6007, 8191, 31231, 59263, 131071, 252151] 96 7,
  recordedState [127, 283, 6007, 31231, 59263, 131071, 252151, 262111] 101 7,
  recordedState [127, 283, 6007, 31231, 59263, 252151, 262111] 84 7,
  recordedState [127, 733, 751, 5503, 15583, 16381, 131071, 131311] 90 7,
  recordedState [127, 733, 6007, 8191, 24337, 131071, 225943] 81 7
]

private def checkpoint18_8 : List H3Band.State := [
  recordedState [127, 733, 6007, 8191, 48673, 225943] 65 7,
  recordedState [127, 733, 6007, 24337, 131071, 225943, 262111] 86 7,
  recordedState [283, 463, 733, 5503, 8191, 31231, 131071, 190753] 91 7,
  recordedState [283, 463, 733, 5503, 8191, 31231, 190753] 74 7,
  recordedState [283, 463, 733, 5503, 31231, 131071, 190753, 262111] 96 7,
  recordedState [283, 463, 733, 5503, 31231, 190753, 262111] 79 7,
  recordedState [283, 487, 733, 751, 5503, 14731, 16381, 131071] 83 7,
  recordedState [283, 487, 733, 9973, 131071, 190753, 262111] 82 7
]

private def checkpoint18_9 : List H3Band.State := [
  recordedState [283, 733, 751, 5503, 14731, 15583, 131071, 262111] 92 7,
  recordedState [283, 733, 4987, 15583, 16381, 131071, 190753] 82 7,
  recordedState [283, 733, 4987, 15583, 16381, 190753] 65 7,
  recordedState [283, 5503, 15583, 16381, 85027, 131071, 190753] 89 7,
  recordedState [463, 733, 751, 5503, 8191, 31231, 71881] 74 7,
  recordedState [463, 733, 751, 5503, 31231, 71881, 262111] 79 7,
  recordedState [463, 733, 5503, 71881, 91621, 131071, 262111] 88 7,
  recordedState [463, 733, 6007, 8191, 20983, 71881] 64 7
]

private def checkpoint18_10 : List H3Band.State := [
  recordedState [463, 733, 6007, 8191, 71881, 167863] 67 7,
  recordedState [463, 733, 6007, 20983, 71881, 262111] 69 7,
  recordedState [463, 6007, 8191, 31231, 71881, 131071, 252151] 90 7,
  recordedState [463, 6007, 31231, 71881, 131071, 252151, 262111] 95 7,
  recordedState [487, 733, 751, 9973, 71881, 131071, 262111] 82 7,
  recordedState [487, 733, 6007, 14731, 16381, 24337] 63 7,
  recordedState [733, 751, 4987, 15583, 16381, 71881] 65 7,
  recordedState [733, 5503, 8191, 59263, 71881, 91621] 73 7
]

private def checkpoint18_11 : List H3Band.State := [
  recordedState [733, 5503, 8191, 59263, 71881, 91621, 131071] 90 7,
  recordedState [733, 5503, 15583, 16381, 131071, 131311, 190753] 91 7,
  recordedState [733, 5503, 59263, 71881, 91621, 262111] 78 7,
  recordedState [733, 6007, 8191, 14731, 15583, 24337] 67 7,
  recordedState [751, 5503, 15583, 16381, 71881, 85027] 72 7,
  recordedState [751, 5503, 15583, 16381, 71881, 85027, 131071] 89 7,
  recordedState [6007, 8191, 31231, 59263, 71881, 252151] 80 7
]

private def checkpoint18 : List H3Band.State := checkpoint18_0 ++ (checkpoint18_1 ++ (checkpoint18_2 ++ (checkpoint18_3 ++ (checkpoint18_4 ++ (checkpoint18_5 ++ (checkpoint18_6 ++ (checkpoint18_7 ++ (checkpoint18_8 ++ (checkpoint18_9 ++ (checkpoint18_10 ++ (checkpoint18_11)))))))))))

private def checkpoint23_0 : List H3Band.State := [
  recordedState [29, 127, 733, 6007, 15583, 16381, 24337, 131071] 83 7,
  recordedState [29, 127, 733, 6007, 15583, 16381, 24337, 4194271] 88 7,
  recordedState [43, 61, 127, 6007, 16381, 524287, 1357513, 4636663] 96 7,
  recordedState [43, 61, 127, 6007, 16381, 579583, 1048573, 1357513] 94 7,
  recordedState [43, 61, 127, 6007, 16381, 678757, 1048573, 4636663] 96 7,
  recordedState [43, 127, 283, 463, 6007, 16381, 1048573, 2861623] 87 7,
  recordedState [43, 127, 283, 733, 6007, 16381, 225943, 524287] 83 7,
  recordedState [43, 127, 283, 733, 6007, 16381, 524287, 1807543] 86 7
]

private def checkpoint23_1 : List H3Band.State := [
  recordedState [43, 127, 283, 6007, 16381, 499711, 678757, 1048573] 95 7,
  recordedState [43, 127, 463, 733, 6007, 16381, 499711, 579583, 1048573] 105 7,
  recordedState [43, 127, 463, 733, 6007, 16381, 499711, 1048573, 4636663] 108 7,
  recordedState [43, 127, 463, 6007, 16381, 357703, 524287, 579583] 94 7,
  recordedState [43, 127, 463, 6007, 16381, 357703, 524287, 4636663] 97 7,
  recordedState [43, 127, 463, 6007, 16381, 524287, 579583, 2861623] 97 7,
  recordedState [43, 127, 463, 16381, 1048573, 2861623, 6799921] 89 7,
  recordedState [43, 127, 733, 6007, 16381, 225943, 579583] 75 7
]

private def checkpoint23_2 : List H3Band.State := [
  recordedState [43, 127, 733, 6007, 16381, 225943, 4636663] 78 7,
  recordedState [43, 127, 733, 6007, 16381, 579583, 1807543] 78 7,
  recordedState [43, 127, 733, 6007, 16381, 1807543, 4636663] 81 7,
  recordedState [43, 127, 733, 6007, 31231, 59263, 131071, 524221, 1048573, 4636663] 133 7,
  recordedState [43, 127, 733, 6007, 31231, 59263, 524221, 579583, 1048573, 4194271] 135 7,
  recordedState [43, 127, 733, 6007, 31231, 59263, 524221, 1048573, 4194271, 4636663] 138 7,
  recordedState [43, 127, 733, 16381, 225943, 524287, 3399961] 84 7,
  recordedState [43, 127, 733, 16381, 225943, 524287, 6799921] 85 7
]

private def checkpoint23_3 : List H3Band.State := [
  recordedState [43, 127, 6007, 16381, 524287, 1357513, 4636663, 7995391] 113 7,
  recordedState [43, 127, 6007, 16381, 579583, 1048573, 1357513, 7995391] 111 7,
  recordedState [43, 127, 6007, 16381, 678757, 1048573, 4636663, 7995391] 113 7,
  recordedState [43, 127, 16381, 499711, 524287, 1357513, 3399961] 96 7,
  recordedState [43, 127, 16381, 499711, 524287, 1357513, 6799921] 97 7,
  recordedState [43, 127, 16381, 499711, 678757, 1048573, 3399961] 96 7,
  recordedState [43, 127, 16381, 499711, 678757, 1048573, 6799921] 97 7,
  recordedState [43, 283, 463, 733, 6007, 8191, 15493, 1048573] 81 7
]

private def checkpoint23_4 : List H3Band.State := [
  recordedState [43, 283, 463, 733, 6007, 8191, 524287, 1983103] 87 7,
  recordedState [43, 283, 463, 733, 6007, 8191, 1048573, 1983103] 88 7,
  recordedState [43, 283, 463, 733, 6007, 15493, 524287, 1048447] 87 7,
  recordedState [43, 283, 463, 733, 6007, 15493, 524287, 2096893] 88 7,
  recordedState [43, 283, 463, 733, 6007, 524287, 1048447, 1983103] 94 7,
  recordedState [43, 283, 6007, 8191, 15493, 524287, 678757] 81 7,
  recordedState [43, 283, 6007, 16381, 1048573, 1881631, 2861623] 92 7,
  recordedState [43, 283, 6007, 678757, 1983103, 2096893] 77 7
]

private def checkpoint23_5 : List H3Band.State := [
  recordedState [43, 463, 733, 6007, 15493, 579583, 2096893] 80 7,
  recordedState [43, 463, 733, 6007, 15493, 1048447, 4636663] 82 7,
  recordedState [43, 463, 733, 6007, 15493, 2096893, 4636663] 83 7,
  recordedState [43, 463, 733, 6007, 579583, 1048447, 1983103] 86 7,
  recordedState [43, 463, 733, 6007, 1048447, 1983103, 4636663] 89 7,
  recordedState [43, 463, 733, 8191, 15493, 1048573, 6799921] 83 7,
  recordedState [43, 463, 733, 15493, 524287, 1048447, 3399961] 88 7,
  recordedState [43, 463, 733, 15493, 524287, 1048447, 6799921] 89 7
]

private def checkpoint23_6 : List H3Band.State := [
  recordedState [43, 463, 16381, 499711, 744727, 1048573, 6799921] 99 7,
  recordedState [43, 733, 6007, 16381, 225943, 524287, 4600447] 90 7,
  recordedState [43, 733, 6007, 16381, 499711, 524287, 579583, 1881631] 109 7,
  recordedState [43, 733, 6007, 16381, 499711, 524287, 1881631, 4636663] 112 7,
  recordedState [43, 6007, 8191, 15493, 678757, 4636663] 76 7,
  recordedState [43, 6007, 16381, 357703, 524287, 579583, 1881631] 99 7,
  recordedState [43, 6007, 31231, 59263, 524221, 524287, 744727, 4194271, 4636663] 140 7,
  recordedState [43, 15493, 678757, 2096893, 6799921] 72 7
]

private def checkpoint23_7 : List H3Band.State := [
  recordedState [43, 15493, 1048447, 1357513, 3399961] 71 7,
  recordedState [43, 16381, 357703, 1048573, 1881631, 6799921] 91 7,
  recordedState [43, 16381, 744727, 1807543, 6799921] 72 7,
  recordedState [43, 16381, 1048573, 1881631, 2861623, 3399961] 93 7,
  recordedState [43, 678757, 1048447, 1983103, 6799921] 78 7,
  recordedState [61, 127, 283, 463, 733, 5503, 6007, 131071] 71 7,
  recordedState [61, 127, 283, 463, 733, 5503, 6007, 4194271] 76 7,
  recordedState [61, 127, 283, 463, 6007, 16381, 252151, 1048573] 84 7
]

private def checkpoint23_8 : List H3Band.State := [
  recordedState [61, 127, 283, 463, 6007, 16381, 1048573, 8068831] 89 7,
  recordedState [61, 127, 463, 733, 5503, 131071, 6799921] 73 7,
  recordedState [61, 127, 463, 733, 5503, 3399961, 4194271] 77 7,
  recordedState [61, 127, 463, 733, 5503, 4194271, 6799921] 78 7,
  recordedState [61, 127, 463, 733, 6007, 48673, 262111, 524287] 86 7,
  recordedState [61, 127, 463, 733, 6007, 48673, 524221] 68 7,
  recordedState [61, 127, 733, 6007, 8191, 24337, 59263, 131071, 524287] 104 7,
  recordedState [61, 127, 733, 6007, 8191, 24337, 59263, 524287, 4194271] 109 7
]

private def checkpoint23_9 : List H3Band.State := [
  recordedState [61, 127, 733, 6007, 24337, 59263, 131071, 2096893] 93 7,
  recordedState [61, 127, 733, 6007, 24337, 59263, 2096893, 4194271] 98 7,
  recordedState [61, 127, 6007, 48673, 262111, 1357513] 69 7,
  recordedState [61, 127, 6007, 48673, 1048447, 1048573, 1357513] 91 7,
  recordedState [61, 283, 463, 733, 6007, 131071, 1397761] 72 7,
  recordedState [61, 283, 733, 5503, 6007, 131071, 1881631] 76 7,
  recordedState [61, 283, 6007, 16381, 252151, 524287, 1881631] 88 7,
  recordedState [61, 283, 6007, 16381, 524287, 1881631, 8068831] 93 7
]

private def checkpoint23_10 : List H3Band.State := [
  recordedState [61, 283, 6007, 16381, 699007, 1048573, 1357513] 90 7,
  recordedState [61, 463, 733, 5503, 6007, 131071, 4600447] 78 7,
  recordedState [61, 463, 733, 5503, 6007, 4194271, 4600447] 83 7,
  recordedState [61, 463, 733, 6007, 16381, 699007, 1048573, 4636663] 102 7,
  recordedState [61, 733, 6007, 48673, 262111, 524287, 1881631] 91 7,
  recordedState [61, 733, 6007, 48673, 524221, 1881631] 73 7,
  recordedState [61, 6007, 16381, 252151, 1881631, 4636663] 83 7,
  recordedState [61, 6007, 16381, 524287, 579583, 678757, 699007] 99 7
]

private def checkpoint23_11 : List H3Band.State := [
  recordedState [61, 6007, 16381, 524287, 678757, 699007, 4636663] 102 7,
  recordedState [61, 6007, 16381, 1008607, 1048573, 1881631, 4636663] 105 7,
  recordedState [61, 6007, 16381, 1881631, 4636663, 8068831] 88 7,
  recordedState [61, 6007, 24337, 59263, 131071, 744727, 1048447] 95 7,
  recordedState [61, 6007, 24337, 59263, 524221, 744727, 1048573] 97 7,
  recordedState [61, 6007, 579583, 1048573, 1357513, 5591041] 90 7,
  recordedState [61, 6007, 1048573, 1357513, 2795521, 4636663] 92 7,
  recordedState [61, 6007, 1048573, 1357513, 4636663, 5591041] 93 7
]

private def checkpoint23_12 : List H3Band.State := [
  recordedState [61, 16381, 252151, 524287, 1881631, 3399961] 89 7,
  recordedState [61, 16381, 252151, 524287, 1881631, 6799921] 90 7,
  recordedState [61, 16381, 524287, 1881631, 3399961, 8068831] 94 7,
  recordedState [61, 16381, 699007, 1048573, 1357513, 3399961] 91 7,
  recordedState [61, 16381, 699007, 1048573, 1357513, 6799921] 92 7,
  recordedState [127, 283, 463, 733, 5503, 6007, 131071, 7995391] 88 7,
  recordedState [127, 283, 463, 733, 5503, 6007, 4194271, 7995391] 93 7,
  recordedState [127, 283, 463, 733, 6007, 131071, 167863, 262111, 1048573] 108 7
]

private def checkpoint23_13 : List H3Band.State := [
  recordedState [127, 283, 463, 733, 6007, 167863, 262111, 524287, 4194271] 112 7,
  recordedState [127, 283, 463, 733, 6007, 167863, 524221, 4194271] 94 7,
  recordedState [127, 283, 463, 6007, 16381, 252151, 1048573, 7995391] 101 7,
  recordedState [127, 283, 733, 751, 5503, 31231, 59263, 262111] 85 7,
  recordedState [127, 283, 733, 751, 5503, 31231, 59263, 524287, 2096893] 107 7,
  recordedState [127, 283, 733, 751, 5503, 31231, 59263, 1048447, 1048573] 107 7,
  recordedState [127, 283, 733, 5503, 6007, 131071, 3615103] 78 7,
  recordedState [127, 283, 733, 5503, 6007, 1048573, 1807543] 80 7
]

private def checkpoint23_14 : List H3Band.State := [
  recordedState [127, 283, 733, 5503, 6007, 3615103, 4194271] 83 7,
  recordedState [127, 283, 733, 5503, 31231, 59263, 524287, 1048447, 6152191] 119 7,
  recordedState [127, 283, 733, 5503, 31231, 59263, 524287, 2096893, 6152191] 120 7,
  recordedState [127, 283, 733, 6007, 8191, 20983, 59263, 1048573] 90 7,
  recordedState [127, 283, 733, 6007, 20983, 59263, 524287, 1048447] 96 7,
  recordedState [127, 283, 733, 6007, 20983, 59263, 524287, 2096893] 97 7,
  recordedState [127, 283, 6007, 31231, 59263, 262111, 1048573, 4194271, 8068831] 131 7,
  recordedState [127, 283, 6007, 131071, 167863, 1048573, 1357513, 2096893] 113 7
]

private def checkpoint23_15 : List H3Band.State := [
  recordedState [127, 283, 6007, 167863, 1048573, 1357513, 2096893, 4194271] 118 7,
  recordedState [127, 463, 733, 5503, 6007, 131071, 2209663] 78 7,
  recordedState [127, 463, 733, 5503, 6007, 2209663, 4194271] 83 7,
  recordedState [127, 463, 733, 5503, 131071, 3399961, 7995391] 89 7,
  recordedState [127, 463, 733, 5503, 131071, 6799921, 7995391] 90 7,
  recordedState [127, 463, 733, 5503, 3399961, 4194271, 7995391] 94 7,
  recordedState [127, 463, 733, 6007, 16381, 335743, 524287, 579583] 98 7,
  recordedState [127, 463, 733, 6007, 16381, 335743, 524287, 4636663] 101 7
]

private def checkpoint23_16 : List H3Band.State := [
  recordedState [127, 463, 733, 6007, 48673, 262111, 499711] 80 7,
  recordedState [127, 463, 733, 6007, 48673, 262111, 524287, 7995391] 103 7,
  recordedState [127, 463, 733, 6007, 48673, 499711, 1048447, 1048573] 102 7,
  recordedState [127, 463, 733, 6007, 48673, 499711, 1048573, 2096893] 103 7,
  recordedState [127, 463, 733, 6007, 48673, 524221, 7995391] 85 7,
  recordedState [127, 463, 733, 6007, 131071, 167863, 579583, 1048573, 2096893] 122 7,
  recordedState [127, 463, 733, 6007, 131071, 167863, 1048573, 2096893, 4636663] 125 7,
  recordedState [127, 463, 733, 6007, 167863, 262111, 4194271, 4636663] 107 7
]

private def checkpoint23_17 : List H3Band.State := [
  recordedState [127, 463, 733, 6007, 167863, 579583, 1048573, 2096893, 4194271] 127 7,
  recordedState [127, 463, 733, 6007, 167863, 1048447, 1048573, 4194271, 4636663] 129 7,
  recordedState [127, 463, 733, 6007, 167863, 1048573, 2096893, 4194271, 4636663] 130 7,
  recordedState [127, 463, 733, 167863, 262111, 524287, 4194271, 6799921] 114 7,
  recordedState [127, 463, 733, 167863, 524221, 4194271, 6799921] 96 7,
  recordedState [127, 463, 6007, 8191, 48673, 1048573, 2861623] 88 7,
  recordedState [127, 463, 6007, 16381, 499711, 524287, 579583, 1008607] 109 7,
  recordedState [127, 463, 6007, 16381, 499711, 524287, 1008607, 4636663] 112 7
]

private def checkpoint23_18 : List H3Band.State := [
  recordedState [127, 463, 6007, 48673, 357703, 524287, 2096893] 92 7,
  recordedState [127, 463, 6007, 48673, 524287, 1048447, 2861623] 94 7,
  recordedState [127, 463, 16381, 252151, 524287, 6799921, 7995391] 102 7,
  recordedState [127, 463, 16381, 524287, 6799921, 7995391, 8068831] 107 7,
  recordedState [127, 733, 751, 5503, 8191, 31231, 59263, 524287, 579583] 110 7,
  recordedState [127, 733, 751, 5503, 8191, 31231, 59263, 524287, 4636663] 113 7,
  recordedState [127, 733, 5503, 6007, 225943, 524287, 579583] 87 7,
  recordedState [127, 733, 5503, 6007, 225943, 524287, 4636663] 90 7
]

private def checkpoint23_19 : List H3Band.State := [
  recordedState [127, 733, 5503, 8191, 31231, 59263, 524287, 579583, 6152191] 123 7,
  recordedState [127, 733, 5503, 31231, 59263, 2096893, 4636663, 6152191] 115 7,
  recordedState [127, 733, 5503, 131071, 3399961, 3615103] 79 7,
  recordedState [127, 733, 5503, 131071, 3615103, 6799921] 80 7,
  recordedState [127, 733, 5503, 1048573, 1807543, 6799921] 82 7,
  recordedState [127, 733, 6007, 8191, 24337, 59263, 131071, 499711] 98 7,
  recordedState [127, 733, 6007, 8191, 24337, 59263, 131071, 524287, 7995391] 121 7,
  recordedState [127, 733, 6007, 8191, 24337, 59263, 499711, 4194271] 103 7
]

private def checkpoint23_20 : List H3Band.State := [
  recordedState [127, 733, 6007, 8191, 24337, 59263, 524287, 4194271, 7995391] 126 7,
  recordedState [127, 733, 6007, 8191, 48673, 225943, 524287] 84 7,
  recordedState [127, 733, 6007, 16381, 24337, 131071, 7230511] 87 7,
  recordedState [127, 733, 6007, 16381, 225943, 524287, 6230527] 92 7,
  recordedState [127, 733, 6007, 20983, 59263, 579583, 1048447] 88 7,
  recordedState [127, 733, 6007, 20983, 59263, 579583, 2096893] 89 7,
  recordedState [127, 733, 6007, 20983, 59263, 1048447, 4636663] 91 7,
  recordedState [127, 733, 6007, 20983, 59263, 2096893, 4636663] 92 7
]

private def checkpoint23_21 : List H3Band.State := [
  recordedState [127, 733, 6007, 24337, 59263, 131071, 2096893, 7995391] 110 7,
  recordedState [127, 733, 6007, 24337, 59263, 499711, 524221, 524287] 106 7,
  recordedState [127, 733, 6007, 24337, 59263, 2096893, 4194271, 7995391] 115 7,
  recordedState [127, 733, 6007, 48673, 225943, 2096893] 73 7,
  recordedState [127, 733, 6007, 48673, 262111, 524287, 3615103] 93 7,
  recordedState [127, 733, 6007, 48673, 524221, 3615103] 75 7,
  recordedState [127, 733, 6007, 48673, 1048447, 1807543] 75 7,
  recordedState [127, 733, 8191, 20983, 59263, 1048573, 3399961] 91 7
]

private def checkpoint23_22 : List H3Band.State := [
  recordedState [127, 733, 8191, 20983, 59263, 1048573, 6799921] 92 7,
  recordedState [127, 733, 20983, 59263, 524287, 1048447, 3399961] 97 7,
  recordedState [127, 733, 20983, 59263, 524287, 1048447, 6799921] 98 7,
  recordedState [127, 751, 5503, 31231, 524221, 1048573, 1357513, 4194271, 4636663] 137 7,
  recordedState [127, 5503, 6007, 499711, 524287, 1357513, 4636663] 102 7,
  recordedState [127, 5503, 6007, 499711, 678757, 1048573, 4636663] 102 7,
  recordedState [127, 5503, 31231, 131071, 524221, 1048573, 1357513, 4636663, 6152191] 145 7,
  recordedState [127, 5503, 31231, 524221, 579583, 1048573, 1357513, 4194271, 6152191] 147 7
]

private def checkpoint23_23 : List H3Band.State := [
  recordedState [127, 6007, 8191, 48673, 499711, 524287, 1357513] 96 7,
  recordedState [127, 6007, 8191, 48673, 499711, 678757, 1048573] 96 7,
  recordedState [127, 6007, 8191, 167863, 524287, 1357513, 4194271, 4636663] 123 7,
  recordedState [127, 6007, 8191, 167863, 678757, 1048573, 4194271, 4636663] 123 7,
  recordedState [127, 6007, 16381, 335743, 579583, 1357513] 81 7,
  recordedState [127, 6007, 20983, 131071, 524221, 579583, 1048573, 1357513] 119 7,
  recordedState [127, 6007, 24337, 59263, 262111, 1048573, 2861623] 99 7,
  recordedState [127, 6007, 31231, 59263, 131071, 252151, 262111, 524287, 579583] 131 7
]

private def checkpoint23_24 : List H3Band.State := [
  recordedState [127, 6007, 31231, 59263, 131071, 252151, 524221, 579583] 113 7,
  recordedState [127, 6007, 31231, 59263, 131071, 524221, 579583, 1008607, 1048573] 135 7,
  recordedState [127, 6007, 48673, 262111, 1357513, 7995391] 86 7,
  recordedState [127, 6007, 48673, 499711, 524287, 678757, 1048447] 102 7,
  recordedState [127, 6007, 48673, 1048447, 1048573, 1357513, 7995391] 108 7,
  recordedState [127, 6007, 131071, 167863, 524287, 579583, 678757, 2096893] 122 7,
  recordedState [127, 6007, 131071, 167863, 524287, 678757, 1048447, 4636663] 124 7,
  recordedState [127, 6007, 131071, 167863, 524287, 678757, 2096893, 4636663] 125 7
]

private def checkpoint23_25 : List H3Band.State := [
  recordedState [127, 6007, 167863, 524287, 579583, 678757, 1048447, 4194271] 126 7,
  recordedState [127, 6007, 167863, 524287, 678757, 1048447, 4194271, 4636663] 129 7,
  recordedState [127, 16381, 252151, 524287, 3615103, 6799921] 92 7,
  recordedState [127, 16381, 335743, 524287, 678757, 6799921] 90 7,
  recordedState [127, 16381, 524287, 3615103, 6799921, 8068831] 97 7,
  recordedState [127, 31231, 59263, 131071, 252151, 262111, 1048573, 6799921] 123 7,
  recordedState [127, 31231, 59263, 131071, 262111, 1048573, 3399961, 8068831] 127 7,
  recordedState [127, 31231, 59263, 131071, 262111, 1048573, 6799921, 8068831] 128 7
]

private def checkpoint23_26 : List H3Band.State := [
  recordedState [127, 31231, 59263, 252151, 262111, 1048573, 3399961, 4194271] 127 7,
  recordedState [127, 31231, 59263, 252151, 262111, 1048573, 4194271, 6799921] 128 7,
  recordedState [127, 31231, 59263, 262111, 1048573, 3399961, 4194271, 8068831] 132 7,
  recordedState [127, 31231, 59263, 262111, 1048573, 4194271, 6799921, 8068831] 133 7,
  recordedState [127, 131071, 167863, 262111, 1357513, 6799921] 92 7,
  recordedState [127, 131071, 167863, 1048447, 1048573, 1357513, 6799921] 114 7,
  recordedState [127, 167863, 262111, 1357513, 3399961, 4194271] 96 7,
  recordedState [127, 167863, 262111, 1357513, 4194271, 6799921] 97 7
]

private def checkpoint23_27 : List H3Band.State := [
  recordedState [127, 167863, 678757, 1048573, 2096893, 4194271, 6799921] 119 7,
  recordedState [127, 167863, 1048447, 1048573, 1357513, 3399961, 4194271] 118 7,
  recordedState [127, 167863, 1048447, 1048573, 1357513, 4194271, 6799921] 119 7,
  recordedState [283, 463, 733, 5503, 31231, 131071, 190753, 524221, 524287] 116 7,
  recordedState [283, 463, 733, 5503, 31231, 190753, 524221, 524287, 4194271] 121 7,
  recordedState [283, 463, 733, 6007, 16381, 499711, 699007, 1048573] 101 7,
  recordedState [283, 463, 6007, 8191, 524287, 1008607, 1983103] 92 7,
  recordedState [283, 733, 751, 8191, 31231, 59263, 1048573, 1397761] 101 7
]

private def checkpoint23_28 : List H3Band.State := [
  recordedState [283, 733, 751, 31231, 59263, 524287, 1048447, 1397761] 107 7,
  recordedState [283, 733, 4987, 15583, 16381, 131071, 190753, 524287] 101 7,
  recordedState [283, 733, 5503, 6007, 131071, 1881631, 7995391] 93 7,
  recordedState [283, 733, 5503, 6007, 131071, 7173721] 72 7,
  recordedState [283, 733, 5503, 6007, 4194271, 7173721] 77 7,
  recordedState [283, 733, 6007, 16381, 335743, 1048573, 1881631] 93 7,
  recordedState [283, 733, 6007, 16381, 699007, 1807543] 74 7,
  recordedState [283, 733, 6007, 131071, 167863, 262111, 524287, 1881631] 112 7
]

private def checkpoint23_29 : List H3Band.State := [
  recordedState [283, 733, 6007, 131071, 167863, 524221, 1881631] 94 7,
  recordedState [283, 733, 6007, 167863, 262111, 524287, 1881631, 4194271] 117 7,
  recordedState [283, 733, 6007, 167863, 524221, 1881631, 4194271] 99 7,
  recordedState [283, 733, 6007, 225943, 1048573, 1397761] 78 7,
  recordedState [283, 733, 6007, 225943, 1048573, 2795521] 79 7,
  recordedState [283, 733, 6007, 524287, 1807543, 2795521] 81 7,
  recordedState [283, 733, 6007, 524287, 1807543, 5591041] 82 7,
  recordedState [283, 733, 8191, 31231, 59263, 1048573, 1397761, 6152191] 114 7
]

private def checkpoint23_30 : List H3Band.State := [
  recordedState [283, 733, 31231, 59263, 524287, 1048447, 1397761, 6152191] 120 7,
  recordedState [283, 751, 5503, 8191, 31231, 59263, 524287, 744727] 102 7,
  recordedState [283, 5503, 6007, 524287, 744727, 1807543] 82 7,
  recordedState [283, 5503, 8191, 31231, 59263, 524287, 744727, 6152191] 115 7,
  recordedState [283, 5503, 31231, 190753, 262111, 524287, 678757, 4194271] 121 7,
  recordedState [283, 5503, 31231, 190753, 524221, 678757, 4194271] 103 7,
  recordedState [283, 6007, 8191, 20983, 59263, 524287, 744727] 92 7,
  recordedState [283, 6007, 16381, 252151, 524287, 1881631, 7995391] 105 7
]

private def checkpoint23_31 : List H3Band.State := [
  recordedState [283, 6007, 16381, 252151, 1048573, 7173721] 85 7,
  recordedState [283, 6007, 16381, 499711, 524287, 678757, 699007] 101 7,
  recordedState [283, 6007, 16381, 524287, 1881631, 7995391, 8068831] 110 7,
  recordedState [283, 6007, 16381, 699007, 1048573, 1357513, 7995391] 107 7,
  recordedState [283, 6007, 499711, 1048573, 1357513, 5591041] 92 7,
  recordedState [463, 733, 751, 5503, 31231, 71881, 262111, 1048573] 99 7,
  recordedState [463, 733, 5503, 6007, 131071, 4600447, 7995391] 95 7,
  recordedState [463, 733, 5503, 6007, 4194271, 4600447, 7995391] 100 7
]

private def checkpoint23_32 : List H3Band.State := [
  recordedState [463, 733, 5503, 31231, 131071, 190753, 262111, 524287, 4636663] 129 7,
  recordedState [463, 733, 5503, 31231, 131071, 190753, 524221, 4636663] 111 7,
  recordedState [463, 733, 5503, 31231, 190753, 262111, 524287, 579583, 4194271] 131 7,
  recordedState [463, 733, 5503, 31231, 190753, 524221, 579583, 4194271] 113 7,
  recordedState [463, 733, 6007, 8191, 15493, 1048573, 6230527] 90 7,
  recordedState [463, 733, 6007, 8191, 71881, 167863] 67 7,
  recordedState [463, 733, 6007, 15493, 524287, 1048447, 6230527] 96 7,
  recordedState [463, 733, 6007, 16381, 579583, 699007, 1048573, 7995391] 116 7
]

private def checkpoint23_33 : List H3Band.State := [
  recordedState [463, 733, 6007, 16381, 699007, 1048573, 4636663, 7995391] 119 7,
  recordedState [463, 733, 6007, 20983, 71881, 262111, 524287] 88 7,
  recordedState [463, 733, 6007, 167863, 262111, 524287, 4194271, 4600447] 119 7,
  recordedState [463, 733, 6007, 167863, 524221, 4194271, 4600447] 101 7,
  recordedState [463, 733, 6007, 499711, 579583, 1048573, 5591041] 101 7,
  recordedState [463, 733, 6007, 499711, 1048573, 2795521, 4636663] 103 7,
  recordedState [463, 733, 6007, 499711, 1048573, 4636663, 5591041] 104 7,
  recordedState [463, 733, 16381, 499711, 699007, 1048573, 6799921] 103 7
]

private def checkpoint23_34 : List H3Band.State := [
  recordedState [463, 6007, 8191, 48673, 499711, 744727, 1048573] 98 7,
  recordedState [463, 6007, 8191, 1008607, 1983103, 4636663] 87 7,
  recordedState [463, 6007, 48673, 499711, 524287, 744727, 1048447] 104 7,
  recordedState [463, 6007, 131071, 167863, 524287, 579583, 744727, 2096893] 124 7,
  recordedState [463, 6007, 131071, 167863, 524287, 744727, 2096893, 4636663] 127 7,
  recordedState [463, 6007, 167863, 524287, 579583, 744727, 2096893, 4194271] 129 7,
  recordedState [463, 6007, 167863, 524287, 744727, 1048447, 4194271, 4636663] 131 7,
  recordedState [463, 6007, 357703, 1048573, 1397761, 4636663] 92 7
]

private def checkpoint23_35 : List H3Band.State := [
  recordedState [463, 6007, 524287, 2795521, 2861623, 4636663] 95 7,
  recordedState [463, 6007, 524287, 2861623, 4636663, 5591041] 96 7,
  recordedState [463, 8191, 15493, 524287, 1008607, 3399961] 86 7,
  recordedState [463, 8191, 15493, 524287, 1008607, 6799921] 87 7,
  recordedState [463, 16381, 335743, 524287, 744727, 6799921] 92 7,
  recordedState [463, 16381, 357703, 524287, 699007, 6799921] 92 7,
  recordedState [463, 16381, 524287, 699007, 2861623, 3399961] 94 7,
  recordedState [463, 16381, 524287, 699007, 2861623, 6799921] 95 7
]

private def checkpoint23_36 : List H3Band.State := [
  recordedState [463, 1008607, 1983103, 2096893, 6799921] 83 7,
  recordedState [487, 733, 6007, 16381, 24337, 471391, 524287] 87 7,
  recordedState [487, 733, 6007, 16381, 24337, 1048573, 3771133] 91 7,
  recordedState [733, 751, 5503, 31231, 59263, 524287, 2096893, 4600447] 114 7,
  recordedState [733, 751, 31231, 59263, 579583, 1048447, 2795521] 100 7,
  recordedState [733, 751, 31231, 59263, 579583, 1397761, 2096893] 100 7,
  recordedState [733, 4987, 15583, 16381, 131071, 190753, 4636663] 96 7,
  recordedState [733, 4987, 15583, 16381, 190753, 579583, 4194271] 98 7
]

private def checkpoint23_37 : List H3Band.State := [
  recordedState [733, 5503, 6007, 131071, 3615103, 4600447] 85 7,
  recordedState [733, 5503, 6007, 1048573, 1807543, 4600447] 87 7,
  recordedState [733, 5503, 6007, 3615103, 4194271, 4600447] 90 7,
  recordedState [733, 5503, 8191, 59263, 71881, 131071, 524287, 732967] 112 7,
  recordedState [733, 5503, 31231, 59263, 524287, 2096893, 4600447, 6152191] 127 7,
  recordedState [733, 5503, 59263, 71881, 91621, 131071, 524287, 2096893] 117 7,
  recordedState [733, 5503, 59263, 71881, 91621, 524287, 1048447, 4194271] 121 7,
  recordedState [733, 5503, 131071, 6799921, 7173721] 74 7
]

private def checkpoint23_38 : List H3Band.State := [
  recordedState [733, 5503, 3399961, 4194271, 7173721] 78 7,
  recordedState [733, 6007, 8191, 15583, 24337, 1885567] 74 7,
  recordedState [733, 6007, 8191, 15583, 24337, 3771133] 75 7,
  recordedState [733, 6007, 8191, 20983, 59263, 1048573, 4600447] 97 7,
  recordedState [733, 6007, 8191, 24337, 1885567, 1994623] 81 7,
  recordedState [733, 6007, 14731, 15583, 24337, 1048447] 74 7,
  recordedState [733, 6007, 16381, 579583, 699007, 1048573, 3615103] 106 7,
  recordedState [733, 6007, 16381, 699007, 1048573, 3615103, 4636663] 109 7
]

private def checkpoint23_39 : List H3Band.State := [
  recordedState [733, 6007, 20983, 59263, 524287, 1048447, 4600447] 103 7,
  recordedState [733, 6007, 31231, 59263, 131071, 524221, 524287, 579583, 699007] 136 7,
  recordedState [733, 6007, 31231, 59263, 131071, 524221, 524287, 699007, 4636663] 139 7,
  recordedState [733, 6007, 31231, 59263, 524221, 524287, 579583, 699007, 4194271] 141 7,
  recordedState [733, 6007, 31231, 59263, 524221, 524287, 699007, 4194271, 4636663] 144 7,
  recordedState [733, 6007, 48673, 262111, 499711, 1881631] 85 7,
  recordedState [733, 6007, 48673, 262111, 524287, 7173721] 87 7,
  recordedState [733, 6007, 48673, 499711, 524287, 1881631, 2096893] 107 7
]

private def checkpoint23_40 : List H3Band.State := [
  recordedState [733, 6007, 48673, 499711, 1048447, 1048573, 1881631] 107 7,
  recordedState [733, 6007, 48673, 524221, 7173721] 69 7,
  recordedState [733, 6007, 131071, 167863, 262111, 579583, 1881631] 104 7,
  recordedState [733, 6007, 131071, 167863, 262111, 1881631, 4636663] 107 7,
  recordedState [733, 6007, 131071, 167863, 579583, 1048447, 1048573, 1881631] 126 7,
  recordedState [733, 6007, 131071, 167863, 579583, 1048573, 1881631, 2096893] 127 7,
  recordedState [733, 6007, 131071, 167863, 1048447, 1048573, 1881631, 4636663] 129 7,
  recordedState [733, 6007, 131071, 167863, 1048573, 1881631, 2096893, 4636663] 130 7
]

private def checkpoint23_41 : List H3Band.State := [
  recordedState [733, 6007, 167863, 262111, 579583, 1881631, 4194271] 109 7,
  recordedState [733, 6007, 167863, 262111, 1881631, 4194271, 4636663] 112 7,
  recordedState [733, 6007, 167863, 524287, 1881631, 2096893, 4194271, 4636663] 134 7,
  recordedState [733, 6007, 167863, 579583, 1048447, 1048573, 1881631, 4194271] 131 7,
  recordedState [733, 6007, 167863, 1048447, 1048573, 1881631, 4194271, 4636663] 134 7,
  recordedState [733, 6007, 579583, 1807543, 5591041] 74 7,
  recordedState [733, 6007, 1807543, 2795521, 4636663] 76 7,
  recordedState [733, 6007, 1807543, 4636663, 5591041] 77 7
]

private def checkpoint23_42 : List H3Band.State := [
  recordedState [733, 16381, 335743, 1048573, 1881631, 3399961] 94 7,
  recordedState [733, 16381, 335743, 1048573, 1881631, 6799921] 95 7,
  recordedState [733, 16381, 699007, 1807543, 6799921] 76 7,
  recordedState [733, 31231, 59263, 1048447, 1397761, 4636663, 6152191] 115 7,
  recordedState [733, 131071, 167863, 262111, 524287, 1881631, 3399961] 113 7,
  recordedState [733, 131071, 167863, 262111, 524287, 1881631, 6799921] 114 7,
  recordedState [733, 131071, 167863, 524221, 1881631, 3399961] 95 7,
  recordedState [733, 131071, 167863, 524221, 1881631, 6799921] 96 7
]

private def checkpoint23_43 : List H3Band.State := [
  recordedState [733, 225943, 1048573, 1397761, 3399961] 79 7,
  recordedState [733, 524287, 1397761, 1807543, 6799921] 82 7,
  recordedState [733, 524287, 1807543, 2795521, 3399961] 82 7,
  recordedState [751, 5503, 15583, 16381, 71881, 85027, 4194271] 94 7,
  recordedState [751, 31231, 131071, 524221, 524287, 579583, 1357513, 5591041] 131 7,
  recordedState [751, 31231, 131071, 524221, 524287, 1357513, 2795521, 4636663] 133 7,
  recordedState [751, 31231, 131071, 524221, 524287, 1357513, 4636663, 5591041] 134 7,
  recordedState [751, 31231, 131071, 524221, 579583, 678757, 1048573, 5591041] 131 7
]

private def checkpoint23_44 : List H3Band.State := [
  recordedState [751, 31231, 131071, 524221, 678757, 1048573, 2795521, 4636663] 133 7,
  recordedState [751, 31231, 524221, 524287, 579583, 1357513, 2795521, 4194271] 135 7,
  recordedState [751, 31231, 524221, 524287, 579583, 1357513, 4194271, 5591041] 136 7,
  recordedState [751, 31231, 524221, 524287, 1357513, 2795521, 4194271, 4636663] 138 7,
  recordedState [751, 31231, 524221, 579583, 678757, 1048573, 2795521, 4194271] 135 7,
  recordedState [751, 31231, 524221, 678757, 1048573, 1397761, 4194271, 4636663] 137 7,
  recordedState [4987, 16381, 744727, 1048573, 1994623, 4194271, 4636663, 6152191] 143 7,
  recordedState [5503, 6007, 357703, 1048573, 1881631, 4636663] 96 7
]

private def checkpoint23_45 : List H3Band.State := [
  recordedState [5503, 6007, 579583, 1048573, 1881631, 2861623] 96 7,
  recordedState [5503, 6007, 744727, 1807543, 4636663] 77 7,
  recordedState [5503, 15583, 16381, 71881, 85027, 4194271, 6152191] 107 7,
  recordedState [5503, 31231, 71881, 1048573, 1357513, 2096893, 6152191] 117 7,
  recordedState [5503, 31231, 131071, 190753, 262111, 579583, 1357513] 109 7,
  recordedState [5503, 31231, 131071, 190753, 579583, 1048447, 1048573, 1357513] 131 7,
  recordedState [5503, 31231, 131071, 190753, 678757, 1048573, 2096893, 4636663] 134 7,
  recordedState [5503, 31231, 190753, 524287, 1357513, 2096893, 4194271, 4636663] 139 7
]

private def checkpoint23_46 : List H3Band.State := [
  recordedState [5503, 31231, 190753, 579583, 678757, 1048573, 2096893, 4194271] 136 7,
  recordedState [5503, 225943, 524287, 744727, 6799921] 81 7,
  recordedState [6007, 8191, 48673, 357703, 1048573, 1881631] 90 7,
  recordedState [6007, 8191, 48673, 744727, 1807543] 71 7,
  recordedState [6007, 15493, 1048447, 1357513, 6230527] 79 7,
  recordedState [6007, 16381, 24337, 524287, 713941, 3771133] 91 7,
  recordedState [6007, 16381, 24337, 524287, 1885567, 5711527] 93 7,
  recordedState [6007, 16381, 252151, 524287, 1881631, 2209663] 95 7
]

private def checkpoint23_47 : List H3Band.State := [
  recordedState [6007, 16381, 252151, 1881631, 4636663, 7995391] 100 7,
  recordedState [6007, 16381, 499711, 678757, 699007, 4636663] 96 7,
  recordedState [6007, 16381, 524287, 579583, 678757, 699007, 7995391] 116 7,
  recordedState [6007, 16381, 524287, 678757, 699007, 4636663, 7995391] 119 7,
  recordedState [6007, 16381, 699007, 1048573, 1357513, 2209663] 97 7,
  recordedState [6007, 16381, 1048573, 1881631, 2861623, 6230527] 101 7,
  recordedState [6007, 16381, 1881631, 4636663, 7995391, 8068831] 105 7,
  recordedState [6007, 24337, 59263, 262111, 499711, 744727, 1048573] 109 7
]

private def checkpoint23_48 : List H3Band.State := [
  recordedState [6007, 31231, 59263, 71881, 1048447, 8068831] 92 7,
  recordedState [6007, 31231, 59263, 262111, 1048573, 4194271, 4600447, 8068831] 138 7,
  recordedState [6007, 48673, 357703, 524287, 1048447, 1881631] 96 7,
  recordedState [6007, 131071, 167863, 1048573, 1357513, 2096893, 4600447] 120 7,
  recordedState [6007, 167863, 1048447, 1048573, 1357513, 4194271, 4600447] 124 7,
  recordedState [6007, 499711, 524287, 579583, 678757, 2795521] 100 7,
  recordedState [6007, 499711, 524287, 579583, 678757, 5591041] 101 7,
  recordedState [6007, 579583, 1048573, 1357513, 5591041, 7995391] 107 7
]

private def checkpoint23_49 : List H3Band.State := [
  recordedState [6007, 1048573, 1357513, 2795521, 4636663, 7995391] 109 7,
  recordedState [16381, 252151, 499711, 1881631, 3399961] 83 7,
  recordedState [16381, 252151, 499711, 1881631, 6799921] 84 7,
  recordedState [16381, 252151, 524287, 1881631, 3399961, 7995391] 106 7,
  recordedState [16381, 499711, 1008607, 1048573, 1881631, 3399961] 105 7,
  recordedState [16381, 499711, 1008607, 1048573, 1881631, 6799921] 106 7,
  recordedState [16381, 499711, 1881631, 3399961, 8068831] 88 7,
  recordedState [16381, 524287, 1881631, 3399961, 7995391, 8068831] 111 7
]

private def checkpoint23_50 : List H3Band.State := [
  recordedState [16381, 524287, 6799921, 7173721, 8068831] 91 7,
  recordedState [16381, 699007, 1048573, 1357513, 3399961, 7995391] 108 7,
  recordedState [31231, 131071, 524221, 524287, 579583, 1357513, 2795521, 6152191] 143 7,
  recordedState [31231, 131071, 524221, 524287, 579583, 1357513, 5591041, 6152191] 144 7,
  recordedState [31231, 131071, 524221, 524287, 1357513, 2795521, 4636663, 6152191] 146 7,
  recordedState [31231, 131071, 524221, 579583, 678757, 1048573, 2795521, 6152191] 143 7,
  recordedState [31231, 131071, 524221, 678757, 1048573, 1397761, 4636663, 6152191] 145 7,
  recordedState [31231, 524221, 524287, 579583, 1357513, 2795521, 4194271, 6152191] 148 7
]

private def checkpoint23_51 : List H3Band.State := [
  recordedState [31231, 524221, 524287, 1357513, 1397761, 4194271, 4636663, 6152191] 150 7,
  recordedState [31231, 524221, 579583, 678757, 1048573, 1397761, 4194271, 6152191] 147 7,
  recordedState [31231, 524221, 678757, 1048573, 1397761, 4194271, 4636663, 6152191] 150 7,
  recordedState [499711, 1048573, 1357513, 1397761, 6799921] 92 7
]

private def checkpoint23 : List H3Band.State := checkpoint23_0 ++ (checkpoint23_1 ++ (checkpoint23_2 ++ (checkpoint23_3 ++ (checkpoint23_4 ++ (checkpoint23_5 ++ (checkpoint23_6 ++ (checkpoint23_7 ++ (checkpoint23_8 ++ (checkpoint23_9 ++ (checkpoint23_10 ++ (checkpoint23_11 ++ (checkpoint23_12 ++ (checkpoint23_13 ++ (checkpoint23_14 ++ (checkpoint23_15 ++ (checkpoint23_16 ++ (checkpoint23_17 ++ (checkpoint23_18 ++ (checkpoint23_19 ++ (checkpoint23_20 ++ (checkpoint23_21 ++ (checkpoint23_22 ++ (checkpoint23_23 ++ (checkpoint23_24 ++ (checkpoint23_25 ++ (checkpoint23_26 ++ (checkpoint23_27 ++ (checkpoint23_28 ++ (checkpoint23_29 ++ (checkpoint23_30 ++ (checkpoint23_31 ++ (checkpoint23_32 ++ (checkpoint23_33 ++ (checkpoint23_34 ++ (checkpoint23_35 ++ (checkpoint23_36 ++ (checkpoint23_37 ++ (checkpoint23_38 ++ (checkpoint23_39 ++ (checkpoint23_40 ++ (checkpoint23_41 ++ (checkpoint23_42 ++ (checkpoint23_43 ++ (checkpoint23_44 ++ (checkpoint23_45 ++ (checkpoint23_46 ++ (checkpoint23_47 ++ (checkpoint23_48 ++ (checkpoint23_49 ++ (checkpoint23_50 ++ (checkpoint23_51)))))))))))))))))))))))))))))))))))))))))))))))))))

private def checkpoint29_0 : List H3Band.State := [
  recordedState [29, 127, 733, 15583, 16381, 24337, 33554167, 49209343] 104 7,
  recordedState [29, 127, 733, 15583, 24337, 4194271, 33548287, 49209343] 112 7,
  recordedState [29, 127, 15583, 16381, 24337, 33554167, 49209343, 384303103] 123 7,
  recordedState [29, 127, 15583, 24337, 4194271, 33548287, 49209343, 384303103] 131 7,
  recordedState [29, 127, 16381, 24337, 33554167, 49209343, 365514847] 109 7,
  recordedState [29, 127, 24337, 4194271, 33548287, 49209343, 365514847] 117 7,
  recordedState [29, 733, 6007, 15583, 24337, 33554167, 66572383] 96 7,
  recordedState [29, 15583, 16381, 24337, 33554167, 49209343, 190650367] 115 7
]

private def checkpoint29_1 : List H3Band.State := [
  recordedState [29, 15583, 24337, 4194271, 33548287, 49209343, 190650367] 123 7,
  recordedState [29, 15583, 24337, 33554167, 66572383, 140900191] 101 7,
  recordedState [43, 127, 283, 733, 16381, 1807543, 16777183, 49209343] 104 7,
  recordedState [43, 127, 463, 1048573, 4636663, 8806261, 33548287, 63963007] 127 7,
  recordedState [43, 127, 733, 16381, 1807543, 16777183, 54399391] 96 7,
  recordedState [43, 127, 16381, 1807543, 16777183, 54399391, 384303103] 115 7,
  recordedState [43, 127, 1807543, 4636663, 33548287, 140900191] 97 7,
  recordedState [43, 283, 733, 6007, 1807543, 16777183, 66572383] 96 7
]

private def checkpoint29_2 : List H3Band.State := [
  recordedState [43, 283, 733, 16381, 1807543, 16777183, 97649791] 98 7,
  recordedState [43, 283, 733, 524287, 1807543, 24412447, 33548287] 102 7,
  recordedState [43, 283, 6007, 1807543, 16777183, 66572383, 384303103] 115 7,
  recordedState [43, 283, 16381, 1807543, 16777183, 97649791, 384303103] 117 7,
  recordedState [43, 283, 524287, 1807543, 24412447, 33548287, 384303103] 121 7,
  recordedState [43, 283, 1048447, 1983103, 16777183, 43440511, 49209343] 119 7,
  recordedState [43, 733, 16381, 1807543, 4636663, 24412447] 86 7,
  recordedState [43, 733, 1807543, 4636663, 33548287, 97649791] 99 7
]

private def checkpoint29_3 : List H3Band.State := [
  recordedState [43, 733, 1807543, 4636663, 49209343, 66572383] 99 7,
  recordedState [43, 6007, 16381, 357703, 524287, 579583, 1881631] 99 7,
  recordedState [43, 6007, 16381, 357703, 524287, 579583, 240848767] 106 7,
  recordedState [43, 16381, 524287, 1807543, 24412447, 26552191] 98 7,
  recordedState [43, 16381, 579583, 1048573, 1357513, 7995391, 24412447] 116 7,
  recordedState [43, 16381, 579583, 1048573, 1357513, 24412447, 255852511] 121 7,
  recordedState [43, 16381, 1807543, 4636663, 24412447, 384303103] 105 7,
  recordedState [43, 524287, 1807543, 26552191, 33548287, 97649791] 111 7
]

private def checkpoint29_4 : List H3Band.State := [
  recordedState [43, 524287, 1807543, 26552191, 49209343, 66572383] 111 7,
  recordedState [43, 579583, 1048573, 1357513, 33548287, 97649791, 255852511] 134 7,
  recordedState [43, 579583, 1048573, 1357513, 33548287, 97649791, 511705021] 135 7,
  recordedState [43, 579583, 1048573, 1357513, 49209343, 66572383, 511705021] 135 7,
  recordedState [43, 1048447, 1983103, 16777183, 43440511, 54399391] 111 7,
  recordedState [43, 1048447, 1983103, 16777183, 54399391, 347524087] 114 7,
  recordedState [43, 1807543, 4636663, 33548287, 97649791, 384303103] 118 7,
  recordedState [43, 1807543, 4636663, 49209343, 66572383, 384303103] 118 7
]

private def checkpoint29_5 : List H3Band.State := [
  recordedState [61, 127, 463, 733, 5503, 4194271, 13599841] 79 7,
  recordedState [61, 127, 463, 5503, 4194271, 13599841, 384303103] 98 7,
  recordedState [61, 283, 463, 733, 6007, 44728351, 67108351] 86 7,
  recordedState [61, 283, 463, 733, 6007, 44728351, 536866807] 89 7,
  recordedState [61, 283, 463, 733, 131071, 44728351, 49209343] 90 7,
  recordedState [61, 283, 463, 733, 1397761, 49209343, 67108351] 94 7,
  recordedState [61, 283, 463, 733, 1397761, 49209343, 536866807] 97 7,
  recordedState [61, 283, 463, 6007, 1048573, 8068831, 66572383] 94 7
]

private def checkpoint29_6 : List H3Band.State := [
  recordedState [61, 283, 463, 6007, 44728351, 67108351, 384303103] 105 7,
  recordedState [61, 283, 463, 6007, 44728351, 384303103, 536866807] 108 7,
  recordedState [61, 283, 463, 16381, 1048573, 8068831, 97649791] 96 7,
  recordedState [61, 283, 463, 1397761, 49209343, 67108351, 384303103] 113 7,
  recordedState [61, 283, 463, 1397761, 49209343, 384303103, 536866807] 116 7,
  recordedState [61, 283, 6007, 1397761, 43440511, 536866807] 91 7,
  recordedState [61, 283, 6007, 1397761, 67108351, 347524087] 91 7,
  recordedState [61, 283, 6007, 1397761, 347524087, 536866807] 94 7
]

private def checkpoint29_7 : List H3Band.State := [
  recordedState [61, 283, 6007, 44728351, 67108351, 173762047] 95 7,
  recordedState [61, 283, 1397761, 49209343, 67108351, 173762047] 103 7,
  recordedState [61, 283, 1397761, 49209343, 173762047, 536866807] 106 7,
  recordedState [61, 463, 733, 131071, 44728351, 54399391] 82 7,
  recordedState [61, 463, 5503, 4194271, 13599841, 190650367] 90 7,
  recordedState [61, 463, 6007, 131071, 1397761, 26552191] 79 7,
  recordedState [61, 463, 1397761, 54399391, 384303103, 536866807] 108 7,
  recordedState [61, 733, 48673, 262111, 524287, 30106093, 49209343] 108 7
]

private def checkpoint29_8 : List H3Band.State := [
  recordedState [61, 733, 48673, 524221, 30106093, 49209343] 90 7,
  recordedState [61, 8191, 24337, 4194271, 8806261, 16777183, 30105601] 117 7,
  recordedState [61, 8191, 24337, 8806261, 15052801, 16777183, 33554167] 119 7,
  recordedState [61, 48673, 262111, 524287, 30106093, 49209343, 384303103] 127 7,
  recordedState [61, 48673, 524221, 30106093, 49209343, 384303103] 109 7,
  recordedState [61, 131071, 1397761, 43440511, 54399391] 84 7,
  recordedState [61, 524287, 13599841, 33548287, 129101311, 240848767] 118 7,
  recordedState [61, 1397761, 54399391, 173762047, 536866807] 98 7
]

private def checkpoint29_9 : List H3Band.State := [
  recordedState [127, 283, 463, 733, 262111, 1048573, 21486463, 49209343, 536866807] 140 7,
  recordedState [127, 283, 463, 733, 262111, 1048573, 49209343, 67108351, 171891703] 140 7,
  recordedState [127, 283, 463, 733, 262111, 1048573, 49209343, 171891703, 536866807] 143 7,
  recordedState [127, 283, 463, 6007, 16381, 252151, 1048573, 511705021] 107 7,
  recordedState [127, 283, 463, 6007, 16381, 1048573, 7995391, 129101311] 110 7,
  recordedState [127, 283, 463, 6007, 16381, 1048573, 129101311, 255852511] 115 7,
  recordedState [127, 283, 463, 6007, 16381, 1048573, 129101311, 511705021] 116 7,
  recordedState [127, 283, 463, 262111, 1048573, 21486463, 49209343, 67108351, 384303103] 156 7
]

private def checkpoint29_10 : List H3Band.State := [
  recordedState [127, 283, 463, 262111, 1048573, 21486463, 49209343, 384303103, 536866807] 159 7,
  recordedState [127, 283, 463, 262111, 1048573, 49209343, 67108351, 171891703, 384303103] 159 7,
  recordedState [127, 283, 463, 262111, 1048573, 49209343, 171891703, 384303103, 536866807] 162 7,
  recordedState [127, 283, 6007, 262111, 1048573, 21486463, 43440511, 536866807] 134 7,
  recordedState [127, 283, 6007, 262111, 1048573, 21486463, 67108351, 347524087] 134 7,
  recordedState [127, 283, 6007, 262111, 1048573, 21486463, 347524087, 536866807] 137 7,
  recordedState [127, 283, 6007, 262111, 1048573, 43440511, 67108351, 171891703] 134 7,
  recordedState [127, 283, 6007, 262111, 1048573, 43440511, 171891703, 536866807] 137 7
]

private def checkpoint29_11 : List H3Band.State := [
  recordedState [127, 283, 6007, 262111, 1048573, 67108351, 171891703, 347524087] 137 7,
  recordedState [127, 283, 131071, 262111, 1048573, 21486463, 43440511, 49209343] 135 7,
  recordedState [127, 283, 131071, 262111, 1048573, 21486463, 49209343, 347524087] 138 7,
  recordedState [127, 283, 262111, 1048573, 21486463, 49209343, 67108351, 173762047] 146 7,
  recordedState [127, 283, 262111, 1048573, 21486463, 49209343, 173762047, 536866807] 149 7,
  recordedState [127, 463, 733, 262111, 1048573, 54399391, 67108351, 171891703] 132 7,
  recordedState [127, 463, 733, 262111, 1048573, 54399391, 171891703, 536866807] 135 7,
  recordedState [127, 463, 5503, 3399961, 15990781, 33554167, 384303103] 117 7
]

private def checkpoint29_12 : List H3Band.State := [
  recordedState [127, 463, 6007, 131071, 262111, 1048573, 26552191, 171891703] 125 7,
  recordedState [127, 463, 6007, 499711, 4636663, 16777183, 32275423, 33548287] 133 7,
  recordedState [127, 463, 16381, 4636663, 16777183, 32275423, 49209343, 63963007] 142 7,
  recordedState [127, 463, 262111, 1048573, 54399391, 67108351, 171891703, 384303103] 151 7,
  recordedState [127, 463, 262111, 1048573, 54399391, 171891703, 384303103, 536866807] 154 7,
  recordedState [127, 463, 1008607, 4636663, 16777183, 33548287, 49209343, 63963007] 148 7,
  recordedState [127, 733, 5503, 8191, 31231, 59263, 579583, 16777183, 49217527] 131 7,
  recordedState [127, 733, 5503, 31231, 59263, 524287, 4636663, 49211527] 116 7
]

private def checkpoint29_13 : List H3Band.State := [
  recordedState [127, 733, 6007, 24337, 28922041, 33548287, 67108351] 109 7,
  recordedState [127, 733, 6007, 24337, 28922041, 33548287, 536866807] 112 7,
  recordedState [127, 733, 6007, 59263, 2096893, 11876377, 16777183] 103 7,
  recordedState [127, 733, 6007, 524287, 1807543, 33548287, 199376887] 111 7,
  recordedState [127, 733, 8191, 24337, 59263, 4194271, 15990781, 16777183, 49209343] 145 7,
  recordedState [127, 733, 24337, 131071, 28922041, 33548287, 49209343] 113 7,
  recordedState [127, 5503, 31231, 59263, 524287, 4636663, 49211527, 384303103] 135 7,
  recordedState [127, 5503, 31231, 524287, 4636663, 49211527, 347518231] 119 7
]

private def checkpoint29_14 : List H3Band.State := [
  recordedState [127, 5503, 225943, 524287, 4636663, 8806261] 91 7,
  recordedState [127, 5503, 3399961, 15990781, 33554167, 173762047] 107 7,
  recordedState [127, 6007, 24337, 28922041, 33548287, 67108351, 384303103] 128 7,
  recordedState [127, 6007, 24337, 28922041, 33548287, 384303103, 536866807] 131 7,
  recordedState [127, 6007, 31231, 59263, 252151, 262111, 579583, 16777183, 67108351] 145 7,
  recordedState [127, 6007, 31231, 59263, 252151, 262111, 579583, 16777183, 536866807] 148 7,
  recordedState [127, 6007, 167863, 524287, 678757, 2096893, 4636663, 67108351] 134 7,
  recordedState [127, 6007, 167863, 524287, 678757, 2096893, 4636663, 536866807] 137 7
]

private def checkpoint29_15 : List H3Band.State := [
  recordedState [127, 6007, 524287, 1807543, 33548287, 199376887, 384303103] 130 7,
  recordedState [127, 6007, 579583, 1048573, 33548287, 116746117, 255852511] 128 7,
  recordedState [127, 6007, 579583, 1048573, 33548287, 116746117, 511705021] 129 7,
  recordedState [127, 8191, 24337, 59263, 524287, 7995391, 8806261, 33554167] 130 7,
  recordedState [127, 8191, 24337, 59263, 524287, 8806261, 33554167, 255852511] 135 7,
  recordedState [127, 8191, 24337, 59263, 524287, 8806261, 33554167, 511705021] 136 7,
  recordedState [127, 8191, 24337, 59263, 4194271, 15990781, 16777183, 49209343, 384303103] 164 7,
  recordedState [127, 8191, 24337, 4194271, 15990781, 16777183, 49209343, 347518231] 148 7
]

private def checkpoint29_16 : List H3Band.State := [
  recordedState [127, 16381, 1048573, 4636663, 8806261, 40773631, 127926013] 128 7,
  recordedState [127, 24337, 131071, 28922041, 33548287, 49209343, 384303103] 132 7,
  recordedState [127, 24337, 28922041, 33548287, 67108351, 140900191] 114 7,
  recordedState [127, 131071, 262111, 1048573, 21486463, 54399391, 347524087] 130 7,
  recordedState [127, 262111, 1048573, 54399391, 67108351, 171891703, 173762047] 141 7,
  recordedState [127, 262111, 1048573, 54399391, 171891703, 173762047, 536866807] 144 7,
  recordedState [127, 335743, 579583, 1357513, 33548287, 49209343] 105 7,
  recordedState [127, 335743, 4636663, 16777183, 33548287, 49209343, 347524087] 140 7
]

private def checkpoint29_17 : List H3Band.State := [
  recordedState [127, 6799921, 33554167, 42967423, 43440511] 95 7,
  recordedState [283, 463, 733, 5503, 31231, 190753, 524221, 524287, 4194271] 121 7,
  recordedState [283, 463, 733, 131071, 262111, 1048573, 21486463, 24412447] 120 7,
  recordedState [283, 463, 733, 131071, 262111, 1048573, 24412447, 171891703] 123 7,
  recordedState [283, 463, 5503, 31231, 190753, 524221, 524287, 4194271, 384303103] 140 7,
  recordedState [283, 463, 6007, 8191, 1008607, 1983103, 16777183] 97 7,
  recordedState [283, 463, 6007, 8191, 1983103, 16777183, 516406783] 106 7,
  recordedState [283, 463, 6007, 16381, 1048573, 8068831, 63463423] 102 7
]

private def checkpoint29_18 : List H3Band.State := [
  recordedState [283, 463, 6007, 252151, 1048573, 7995391, 66572383] 106 7,
  recordedState [283, 463, 6007, 262111, 1048573, 33292033, 171891703, 384303103] 138 7,
  recordedState [283, 463, 6007, 8068831, 66572383, 511703623] 97 7,
  recordedState [283, 463, 16381, 252151, 1048573, 7995391, 97649791] 108 7,
  recordedState [283, 463, 16381, 252151, 1048573, 97649791, 255852511] 113 7,
  recordedState [283, 463, 16381, 252151, 1048573, 97649791, 511705021] 114 7,
  recordedState [283, 463, 16381, 8068831, 97649791, 511703623] 99 7,
  recordedState [283, 463, 131071, 262111, 1048573, 21486463, 24412447, 384303103] 139 7
]

private def checkpoint29_19 : List H3Band.State := [
  recordedState [283, 463, 131071, 1397761, 31981567, 140900191] 96 7,
  recordedState [283, 463, 262111, 1048573, 21486463, 49209343, 67108351, 190650367] 148 7,
  recordedState [283, 463, 262111, 1048573, 21486463, 49209343, 190650367, 536866807] 151 7,
  recordedState [283, 463, 262111, 1048573, 33292033, 140900191, 171891703] 124 7,
  recordedState [283, 463, 262111, 1048573, 49209343, 67108351, 171891703, 190650367] 151 7,
  recordedState [283, 463, 1048573, 8068831, 97649791, 511611391] 105 7,
  recordedState [283, 733, 5503, 6007, 131071, 7995391, 30106093] 97 7,
  recordedState [283, 733, 5503, 31231, 524221, 524287, 4194271, 176637277] 122 7
]

private def checkpoint29_20 : List H3Band.State := [
  recordedState [283, 733, 5503, 1881631, 15990781, 49209343, 67108351] 116 7,
  recordedState [283, 733, 5503, 1881631, 15990781, 49209343, 536866807] 119 7,
  recordedState [283, 733, 5503, 7995391, 15053047, 49209343, 67108351] 118 7,
  recordedState [283, 733, 5503, 15990781, 49209343, 67108351, 240848767] 123 7,
  recordedState [283, 733, 225943, 1048573, 49209343, 357826687] 99 7,
  recordedState [283, 733, 7995391, 15053047, 66113041, 536866807] 109 7,
  recordedState [283, 733, 15053047, 66113041, 67108351, 255852511] 111 7,
  recordedState [283, 733, 15990781, 66113041, 240848767, 536866807] 114 7
]

private def checkpoint29_21 : List H3Band.State := [
  recordedState [283, 5503, 31231, 190753, 524221, 524287, 4194271, 173762047] 130 7,
  recordedState [283, 5503, 31231, 524221, 524287, 4194271, 176637277, 384303103] 141 7,
  recordedState [283, 5503, 1881631, 15990781, 49209343, 67108351, 384303103] 135 7,
  recordedState [283, 5503, 8806261, 15053047, 31981567, 67108351] 108 7,
  recordedState [283, 6007, 16381, 252151, 1048573, 7173721] 85 7,
  recordedState [283, 131071, 262111, 1048573, 21486463, 24412447, 173762047] 129 7,
  recordedState [283, 225943, 1048573, 2795521, 49209343, 384303103] 111 7,
  recordedState [283, 225943, 1048573, 49209343, 357826687, 384303103] 118 7
]

private def checkpoint29_22 : List H3Band.State := [
  recordedState [283, 499711, 678757, 16777183, 22368223, 33548287, 49209343] 135 7,
  recordedState [283, 1807543, 16777183, 66572383, 384303103, 529000447] 126 7,
  recordedState [283, 1881631, 15990781, 66113041, 384303103, 536866807] 126 7,
  recordedState [283, 7995391, 15053047, 66113041, 67108351, 384303103] 125 7,
  recordedState [283, 7995391, 15053047, 66113041, 384303103, 536866807] 128 7,
  recordedState [283, 15990781, 66113041, 67108351, 240848767, 384303103] 130 7,
  recordedState [283, 15990781, 66113041, 240848767, 384303103, 536866807] 133 7,
  recordedState [463, 733, 6007, 16381, 1048573, 4636663, 22368253, 127926013] 128 7
]

private def checkpoint29_23 : List H3Band.State := [
  recordedState [463, 733, 6007, 499711, 1048573, 4636663, 22368253, 33548287] 131 7,
  recordedState [463, 733, 6007, 1048447, 1983103, 16777183, 24922111] 110 7,
  recordedState [463, 733, 16381, 499711, 1048573, 4636663, 22368253, 49209343] 133 7,
  recordedState [463, 733, 31231, 190753, 524221, 524287, 4194271, 199340671] 128 7,
  recordedState [463, 733, 262111, 1048573, 21486463, 49209343, 294428671, 536866807] 153 7,
  recordedState [463, 733, 262111, 1048573, 49209343, 67108351, 171891703, 294428671] 153 7,
  recordedState [463, 733, 262111, 1048573, 49209343, 171891703, 294428671, 536866807] 156 7,
  recordedState [463, 733, 1048573, 4636663, 11184127, 33548287, 49209343, 63963007] 150 7
]

private def checkpoint29_24 : List H3Band.State := [
  recordedState [463, 733, 1048573, 4636663, 11184127, 33548287, 49209343, 127926013] 151 7,
  recordedState [463, 733, 4194271, 13599841, 341053927] 82 7,
  recordedState [463, 733, 44728351, 67108351, 207397681] 87 7,
  recordedState [463, 5503, 3399961, 15990781, 33554167, 190650367] 109 7,
  recordedState [463, 5503, 4194271, 4600447, 8806261, 15990781] 102 7,
  recordedState [463, 6007, 8191, 1983103, 4636663, 32275423] 92 7,
  recordedState [463, 6007, 16381, 252151, 1048573, 294428671, 511705021] 120 7,
  recordedState [463, 6007, 16381, 1048573, 4636663, 22368253, 127926013, 384303103] 147 7
]

private def checkpoint29_25 : List H3Band.State := [
  recordedState [463, 6007, 16381, 1048573, 7995391, 129101311, 294428671] 123 7,
  recordedState [463, 6007, 16381, 1048573, 129101311, 255852511, 294428671] 128 7,
  recordedState [463, 6007, 1048447, 1983103, 16777183, 24922111, 384303103] 129 7,
  recordedState [463, 6007, 1397761, 26552191, 255850591] 84 7,
  recordedState [463, 6007, 4636663, 16777183, 32275423, 63963007, 66572383] 134 7,
  recordedState [463, 15493, 2096893, 16777183, 49209343, 199376887, 384303103] 139 7,
  recordedState [463, 16381, 499711, 1048573, 4636663, 22368253, 49209343, 384303103] 152 7,
  recordedState [463, 16381, 524287, 699007, 6799921, 22892983] 98 7
]

private def checkpoint29_26 : List H3Band.State := [
  recordedState [463, 16381, 1008607, 4636663, 16777183, 24412447, 127926013] 130 7,
  recordedState [463, 16381, 1048573, 4636663, 22368253, 63963007, 140900191] 132 7,
  recordedState [463, 16381, 1048573, 4636663, 22368253, 127926013, 140900191] 133 7,
  recordedState [463, 16381, 4636663, 16777183, 24412447, 127926013, 516406783] 139 7,
  recordedState [463, 16381, 4636663, 16777183, 32275423, 97649791, 127926013] 137 7,
  recordedState [463, 31231, 190753, 524221, 524287, 4194271, 199340671, 384303103] 147 7,
  recordedState [463, 167863, 262111, 1048573, 26552191, 33292033, 49209343] 129 7,
  recordedState [463, 262111, 1048573, 21486463, 49209343, 67108351, 294428671, 384303103] 169 7
]

private def checkpoint29_27 : List H3Band.State := [
  recordedState [463, 262111, 1048573, 21486463, 49209343, 294428671, 384303103, 536866807] 172 7,
  recordedState [463, 262111, 1048573, 21486463, 54399391, 190650367, 536866807] 143 7,
  recordedState [463, 262111, 1048573, 54399391, 67108351, 171891703, 190650367] 143 7,
  recordedState [463, 262111, 1048573, 54399391, 171891703, 190650367, 536866807] 146 7,
  recordedState [463, 499711, 4636663, 16777183, 32275423, 49209343, 66572383] 140 7,
  recordedState [463, 524287, 4636663, 24412447, 32275423, 33548287, 127926013] 141 7,
  recordedState [463, 744727, 2096893, 4636663, 16777183, 21486463, 49209343, 67108351] 161 7,
  recordedState [463, 744727, 2096893, 4636663, 16777183, 21486463, 49209343, 536866807] 164 7
]

private def checkpoint29_28 : List H3Band.State := [
  recordedState [463, 744727, 2096893, 4636663, 16777183, 49209343, 67108351, 171891703] 164 7,
  recordedState [463, 1008607, 4636663, 16777183, 33548287, 97649791, 127926013] 143 7,
  recordedState [463, 1048573, 4636663, 11184127, 33548287, 49209343, 63963007, 384303103] 169 7,
  recordedState [463, 2096893, 4636663, 16777183, 21486463, 49209343, 67108351, 381300223] 170 7,
  recordedState [463, 2096893, 4636663, 16777183, 21486463, 49209343, 381300223, 536866807] 173 7,
  recordedState [463, 4636663, 16777183, 33548287, 97649791, 127926013, 516406783] 152 7,
  recordedState [463, 4636663, 16777183, 49209343, 66572383, 127926013, 516406783] 152 7,
  recordedState [733, 751, 31231, 59263, 579583, 1397761, 2096893] 100 7
]

private def checkpoint29_29 : List H3Band.State := [
  recordedState [733, 4987, 16381, 190753, 8819977, 16777183, 67108351] 116 7,
  recordedState [733, 4987, 16381, 190753, 8819977, 16777183, 536866807] 119 7,
  recordedState [733, 5503, 1881631, 15990781, 54399391, 536866807] 111 7,
  recordedState [733, 5503, 7995391, 15053047, 54399391, 67108351] 110 7,
  recordedState [733, 5503, 7995391, 15053047, 54399391, 536866807] 113 7,
  recordedState [733, 5503, 15990781, 54399391, 67108351, 240848767] 115 7,
  recordedState [733, 5503, 15990781, 54399391, 240848767, 536866807] 118 7,
  recordedState [733, 6007, 8191, 24337, 524287, 7995391, 33554167, 60211201] 132 7
]

private def checkpoint29_30 : List H3Band.State := [
  recordedState [733, 6007, 8191, 24337, 524287, 30105601, 33554167, 511705021] 137 7,
  recordedState [733, 6007, 8191, 24337, 33554167, 60211201, 127926013] 117 7,
  recordedState [733, 6007, 48673, 262111, 127926013, 240848767] 100 7,
  recordedState [733, 6007, 48673, 1048447, 1048573, 127926013, 240848767] 122 7,
  recordedState [733, 6007, 131071, 167863, 1048573, 1881631, 2096893, 4636663] 130 7,
  recordedState [733, 6007, 131071, 167863, 1048573, 2096893, 4636663, 240848767] 137 7,
  recordedState [733, 6007, 1881631, 7995391, 12458791, 536866807] 108 7,
  recordedState [733, 6007, 1881631, 12458791, 67108351, 255852511] 110 7
]

private def checkpoint29_31 : List H3Band.State := [
  recordedState [733, 6007, 1881631, 12458791, 67108351, 511705021] 111 7,
  recordedState [733, 6007, 1881631, 12458791, 255852511, 536866807] 113 7,
  recordedState [733, 6007, 7995391, 12458791, 67108351, 240848767] 112 7,
  recordedState [733, 6007, 7995391, 12458791, 240848767, 536866807] 115 7,
  recordedState [733, 6007, 12458791, 30106093, 31981567, 67108351] 111 7,
  recordedState [733, 8191, 24337, 59263, 16777183, 24412447, 33554167, 511705021] 145 7,
  recordedState [733, 8191, 24337, 524287, 4194271, 15052801, 15990781, 49209343] 141 7,
  recordedState [733, 8191, 24337, 524287, 4194271, 49209343, 60211201, 255852511] 147 7
]

private def checkpoint29_32 : List H3Band.State := [
  recordedState [733, 8191, 24337, 524287, 4194271, 49209343, 60211201, 511705021] 148 7,
  recordedState [733, 8191, 24337, 4194271, 7995391, 15052801, 16777183, 49209343] 145 7,
  recordedState [733, 8191, 24337, 11725663, 16777183, 30105601, 33554167] 124 7,
  recordedState [733, 8191, 24337, 30105601, 33554167, 49209343, 127926013] 129 7,
  recordedState [733, 15583, 16381, 24337, 33554167, 49209343, 241369087] 120 7,
  recordedState [733, 15583, 16381, 33554167, 49209343, 358532683] 106 7,
  recordedState [733, 15583, 24337, 4194271, 33548287, 49209343, 241369087] 128 7,
  recordedState [733, 15583, 24337, 33554167, 49209343, 241324891] 106 7
]

private def checkpoint29_33 : List H3Band.State := [
  recordedState [733, 15583, 4194271, 33548287, 49209343, 358532683] 114 7,
  recordedState [733, 16381, 24337, 28922041, 33292033, 49209343] 103 7,
  recordedState [733, 16381, 225943, 6799921, 16777183, 22368253] 102 7,
  recordedState [733, 16381, 524287, 1807543, 24412447, 24922111] 102 7,
  recordedState [733, 24337, 14461021, 24412447, 33548287, 67108351] 113 7,
  recordedState [733, 24337, 14461021, 33292033, 33548287, 49209343] 113 7,
  recordedState [733, 24337, 28922041, 49209343, 66572383, 67108351] 116 7,
  recordedState [733, 24337, 28922041, 49209343, 66572383, 536866807] 119 7
]

private def checkpoint29_34 : List H3Band.State := [
  recordedState [733, 59263, 1048447, 13599841, 16777183, 21318727] 107 7,
  recordedState [733, 131071, 167863, 262111, 524287, 1881631, 13599841] 115 7,
  recordedState [733, 131071, 167863, 524221, 1881631, 13599841] 97 7,
  recordedState [733, 131071, 1881631, 7995391, 12458791, 49209343] 109 7,
  recordedState [733, 131071, 15053047, 49209343, 199340671, 511705021] 122 7,
  recordedState [733, 225943, 524287, 11184127, 13599841, 33548287] 108 7,
  recordedState [733, 262111, 524287, 1881631, 6799921, 171891703, 536866807] 136 7,
  recordedState [733, 262111, 524287, 6799921, 67108351, 171891703, 240848767] 140 7
]

private def checkpoint29_35 : List H3Band.State := [
  recordedState [733, 262111, 524287, 6799921, 171891703, 240848767, 536866807] 143 7,
  recordedState [733, 262111, 524287, 30106093, 49209343, 380038783] 115 7,
  recordedState [733, 262111, 1881631, 16777183, 23752423, 49209343] 112 7,
  recordedState [733, 262111, 3399961, 16777183, 21486463, 30106093, 67108351] 138 7,
  recordedState [733, 524221, 1881631, 6799921, 171891703, 536866807] 118 7,
  recordedState [733, 524221, 6799921, 67108351, 171891703, 240848767] 122 7,
  recordedState [733, 524221, 6799921, 171891703, 240848767, 536866807] 125 7,
  recordedState [733, 524221, 30106093, 49209343, 380038783] 97 7
]

private def checkpoint29_36 : List H3Band.State := [
  recordedState [733, 524287, 1807543, 24922111, 33548287, 97649791] 115 7,
  recordedState [733, 524287, 1807543, 49209343, 66572383, 199376887] 118 7,
  recordedState [733, 1048447, 1983103, 16777183, 40773631, 54399391] 115 7,
  recordedState [733, 1807543, 4636663, 33548287, 65608453] 93 7,
  recordedState [751, 31231, 59263, 579583, 1397761, 2096893, 384303103] 119 7,
  recordedState [751, 31231, 524221, 579583, 1357513, 4194271, 5591041, 16777183] 141 7,
  recordedState [751, 31231, 579583, 1397761, 2096893, 347518231] 103 7,
  recordedState [4987, 16381, 190753, 8819977, 16777183, 67108351, 384303103] 135 7
]

private def checkpoint29_37 : List H3Band.State := [
  recordedState [5503, 6007, 131071, 1881631, 15990781, 26552191] 101 7,
  recordedState [5503, 8191, 31231, 524287, 579583, 15052801, 196870111, 384303103] 148 7,
  recordedState [5503, 15583, 16381, 71881, 85027, 33554167, 98435053] 114 7,
  recordedState [5503, 15583, 16381, 71881, 33554167, 196870111, 348270583] 127 7,
  recordedState [5503, 15583, 16381, 85027, 33554167, 36803071, 196870111] 124 7,
  recordedState [5503, 15583, 71881, 85027, 33548287, 33554167, 196870111] 126 7,
  recordedState [5503, 15583, 85027, 4194271, 33548287, 36803071, 196870111] 132 7,
  recordedState [5503, 31231, 59263, 524287, 4636663, 49211527, 190650367] 127 7
]

private def checkpoint29_38 : List H3Band.State := [
  recordedState [5503, 579583, 1048573, 2861623, 30106093, 49209343] 113 7,
  recordedState [5503, 1881631, 15990781, 54399391, 67108351, 384303103] 127 7,
  recordedState [5503, 1881631, 15990781, 54399391, 384303103, 536866807] 130 7,
  recordedState [5503, 2209663, 4194271, 24412447, 43440511] 95 7,
  recordedState [5503, 2209663, 4194271, 24412447, 347524087] 98 7,
  recordedState [5503, 2209663, 33554167, 43440511, 97649791] 100 7,
  recordedState [5503, 2209663, 33554167, 97649791, 347524087] 103 7,
  recordedState [5503, 3615103, 4194271, 4600447, 49209343, 384303103] 122 7
]

private def checkpoint29_39 : List H3Band.State := [
  recordedState [5503, 13599841, 15990781, 33292033, 43440511] 100 7,
  recordedState [5503, 13599841, 15990781, 33292033, 347524087] 103 7,
  recordedState [6007, 8191, 24337, 524287, 7995391, 33554167, 60211201, 384303103] 151 7,
  recordedState [6007, 15493, 2096893, 16777183, 43440511, 199376887] 114 7,
  recordedState [6007, 15493, 2096893, 16777183, 199376887, 347524087] 117 7,
  recordedState [6007, 15583, 24337, 33554167, 66572383, 87068671] 108 7,
  recordedState [6007, 16381, 24337, 3771133, 16777183, 22846111] 101 7,
  recordedState [6007, 16381, 499711, 1048573, 4636663, 22368253, 347524087] 130 7
]

private def checkpoint29_40 : List H3Band.State := [
  recordedState [6007, 16381, 524287, 2209663, 30106093, 129101311] 108 7,
  recordedState [6007, 16381, 1048573, 4636663, 22368253, 127926013, 173762047] 137 7,
  recordedState [6007, 24337, 59263, 262111, 744727, 1048573, 127926013] 117 7,
  recordedState [6007, 24337, 59263, 262111, 1048573, 127926013, 381300223] 126 7,
  recordedState [6007, 24337, 28922041, 33548287, 67108351, 190650367] 120 7,
  recordedState [6007, 24337, 28922041, 33548287, 190650367, 536866807] 123 7,
  recordedState [6007, 31231, 131071, 262111, 524287, 579583, 15052801, 129101311] 141 7,
  recordedState [6007, 31231, 131071, 524221, 579583, 15052801, 129101311] 123 7
]

private def checkpoint29_41 : List H3Band.State := [
  recordedState [6007, 48673, 262111, 1881631, 127926013, 384303103] 112 7,
  recordedState [6007, 48673, 262111, 127926013, 240848767, 384303103] 119 7,
  recordedState [6007, 48673, 1048447, 1048573, 1881631, 127926013, 384303103] 134 7,
  recordedState [6007, 48673, 1048447, 1048573, 127926013, 240848767, 384303103] 141 7,
  recordedState [6007, 59263, 2096893, 16777183, 21318727, 26552191] 112 7,
  recordedState [6007, 131071, 167863, 1048573, 1881631, 2096893, 4636663, 384303103] 149 7,
  recordedState [6007, 131071, 1048573, 1357513, 2096893, 4600447, 21486463] 127 7,
  recordedState [6007, 167863, 524287, 678757, 4636663, 67108351, 532610821] 135 7
]

private def checkpoint29_42 : List H3Band.State := [
  recordedState [6007, 262111, 1048573, 21486463, 43440511, 294428671, 536866807] 147 7,
  recordedState [6007, 262111, 1048573, 21486463, 67108351, 294428671, 347524087] 147 7,
  recordedState [6007, 262111, 1048573, 21486463, 294428671, 347524087, 536866807] 150 7,
  recordedState [6007, 262111, 16777183, 21486463, 26552191, 30106093, 33554167] 143 7,
  recordedState [6007, 524287, 1807543, 33548287, 190650367, 199376887] 122 7,
  recordedState [6007, 579583, 1048573, 1357513, 21319741, 33548287] 111 7,
  recordedState [6007, 678757, 699007, 4636663, 7995391, 16777183, 33548287] 135 7,
  recordedState [6007, 1048573, 4636663, 11184127, 33548287, 43440511, 63963007] 144 7
]

private def checkpoint29_43 : List H3Band.State := [
  recordedState [6007, 1048573, 4636663, 11184127, 33548287, 63963007, 347524087] 147 7,
  recordedState [6007, 1807543, 16777183, 66572383, 384303103, 398753791] 130 7,
  recordedState [6007, 1881631, 7995391, 12458791, 67108351, 384303103] 124 7,
  recordedState [6007, 1881631, 7995391, 12458791, 384303103, 536866807] 127 7,
  recordedState [6007, 1881631, 12458791, 67108351, 255852511, 384303103] 129 7,
  recordedState [6007, 7995391, 12458791, 67108351, 240848767, 384303103] 131 7,
  recordedState [8191, 15493, 678757, 16777183, 49209343, 398753791] 114 7,
  recordedState [8191, 24337, 59263, 4194271, 15990781, 16777183, 49209343, 190650367] 156 7
]

private def checkpoint29_44 : List H3Band.State := [
  recordedState [8191, 24337, 499711, 4194271, 8806261, 15052801] 105 7,
  recordedState [8191, 24337, 524287, 4194271, 49209343, 60211201, 384303103, 511705021] 167 7,
  recordedState [8191, 24337, 524287, 8806261, 30105601, 31981567, 33554167] 134 7,
  recordedState [8191, 24337, 4194271, 7995391, 15052801, 16777183, 49209343, 384303103] 164 7,
  recordedState [8191, 24337, 4194271, 8806261, 15052801, 16777183, 31981567] 135 7,
  recordedState [8191, 24337, 30105601, 33554167, 49209343, 127926013, 384303103] 148 7,
  recordedState [8191, 24337, 33554167, 60211201, 127926013, 140900191] 122 7,
  recordedState [8191, 48673, 225943, 524287, 24412447, 384303103] 108 7
]

private def checkpoint29_45 : List H3Band.State := [
  recordedState [8191, 48673, 499711, 678757, 1048573, 24412447] 101 7,
  recordedState [8191, 48673, 1048573, 49209343, 63963007, 172404277] 117 7,
  recordedState [8191, 225943, 524287, 49209343, 49451767, 384303103] 119 7,
  recordedState [8191, 499711, 678757, 1048573, 49209343, 49451767] 112 7,
  recordedState [15493, 2096893, 16777183, 49209343, 173762047, 199376887] 129 7,
  recordedState [15583, 16381, 24337, 4194271, 24412447, 87068671] 105 7,
  recordedState [15583, 16381, 24337, 33554167, 87068671, 97649791] 110 7,
  recordedState [15583, 16381, 33554167, 49209343, 358532683, 384303103] 125 7
]

private def checkpoint29_46 : List H3Band.State := [
  recordedState [15583, 4194271, 33548287, 49209343, 358532683, 384303103] 133 7,
  recordedState [16381, 190753, 8819977, 16777183, 67108351, 467900287] 123 7,
  recordedState [16381, 252151, 6799921, 127926013, 240848767] 99 7,
  recordedState [16381, 357703, 524287, 579583, 1881631, 529000447] 110 7,
  recordedState [16381, 357703, 524287, 579583, 240848767, 529000447] 117 7,
  recordedState [16381, 499711, 1008607, 1048573, 13599841, 15053047] 110 7,
  recordedState [16381, 499711, 1048573, 4636663, 22368253, 49209343, 173762047] 142 7,
  recordedState [16381, 499711, 1048573, 13599841, 15053047, 516406783] 119 7
]

private def checkpoint29_47 : List H3Band.State := [
  recordedState [16381, 678757, 699007, 4636663, 16777183, 49209343, 255852511] 142 7,
  recordedState [16381, 678757, 699007, 4636663, 16777183, 49209343, 511705021] 143 7,
  recordedState [16381, 1048573, 1357513, 3399961, 7995391, 22368223] 113 7,
  recordedState [16381, 1048573, 4636663, 11184127, 49209343, 127926013, 347524087] 150 7,
  recordedState [16381, 1881631, 6799921, 63963007, 129101311] 100 7,
  recordedState [16381, 3399961, 15053047, 16777183, 129101311, 511705021] 129 7,
  recordedState [16381, 6799921, 63963007, 129101311, 240848767] 107 7,
  recordedState [16381, 33554167, 49209343, 358532683, 365514847] 111 7
]

private def checkpoint29_48 : List H3Band.State := [
  recordedState [20983, 1048447, 6799921, 16777183, 60211201, 384303103] 125 7,
  recordedState [20983, 2096893, 4636663, 30105601, 140900191] 99 7,
  recordedState [24337, 1885567, 11423053, 16777183, 33548287, 49209343] 123 7,
  recordedState [31231, 59263, 524221, 4636663, 8806261, 16777183, 22368223, 33554167] 158 7,
  recordedState [31231, 131071, 524221, 1357513, 4636663, 16777183, 89456671, 98435053] 160 7,
  recordedState [31231, 524221, 579583, 1048573, 32275423, 49209343, 60211201, 536866807] 168 7,
  recordedState [31231, 524221, 579583, 1357513, 2795521, 4194271, 16777183, 49217527] 156 7,
  recordedState [31231, 524221, 579583, 1357513, 4194271, 16777183, 89456671, 196870111] 163 7
]

private def checkpoint29_49 : List H3Band.State := [
  recordedState [31231, 524221, 678757, 1048573, 1397761, 4194271, 4636663, 6152191] 150 7,
  recordedState [31231, 524221, 678757, 1048573, 1397761, 4194271, 4636663, 196870111] 155 7,
  recordedState [31231, 524221, 1357513, 2795521, 4636663, 16777183, 49217527, 536866807] 166 7,
  recordedState [31231, 524221, 1357513, 4636663, 16777183, 49217527, 67108351, 357826687] 170 7,
  recordedState [31231, 524221, 1357513, 4636663, 16777183, 49217527, 357826687, 536866807] 173 7,
  recordedState [48673, 262111, 524287, 15053047, 31981567, 49209343, 384303103] 145 7,
  recordedState [48673, 262111, 1881631, 127926013, 140900191] 98 7,
  recordedState [48673, 499711, 524287, 678757, 1048447, 24412447] 107 7
]

private def checkpoint29_50 : List H3Band.State := [
  recordedState [48673, 499711, 1048447, 1048573, 49209343, 240848767, 384303103] 146 7,
  recordedState [48673, 524287, 1048447, 49209343, 63963007, 172404277] 123 7,
  recordedState [48673, 1048447, 1048573, 1881631, 127926013, 140900191] 120 7,
  recordedState [48673, 1048447, 1048573, 63963007, 140900191, 240848767] 126 7,
  recordedState [48673, 1048573, 2096893, 24412447, 63963007, 347524087] 125 7,
  recordedState [131071, 167863, 524287, 678757, 2096893, 4636663, 97649791] 132 7,
  recordedState [131071, 262111, 1048573, 21486463, 43440511, 49209343, 294428671] 148 7,
  recordedState [131071, 1881631, 8806261, 12458791, 31981567] 99 7
]

private def checkpoint29_51 : List H3Band.State := [
  recordedState [131071, 12458791, 140900191, 240848767, 511705021] 114 7,
  recordedState [131071, 15053047, 49209343, 199340671, 255852511, 384303103] 140 7,
  recordedState [131071, 15053047, 49209343, 199340671, 384303103, 511705021] 141 7,
  recordedState [167863, 262111, 4636663, 8806261, 30106093, 33554167] 120 7,
  recordedState [167863, 1048447, 1048573, 4636663, 8806261, 30106093, 33554167] 142 7,
  recordedState [252151, 1881631, 2209663, 16777183, 33548287, 49209343] 124 7,
  recordedState [252151, 1881631, 6799921, 16777183, 31981567, 33548287] 125 7,
  recordedState [262111, 524287, 1881631, 6799921, 67108351, 171891703, 384303103] 152 7
]

private def checkpoint29_52 : List H3Band.State := [
  recordedState [262111, 524287, 1881631, 6799921, 171891703, 384303103, 536866807] 155 7,
  recordedState [262111, 524287, 6799921, 67108351, 171891703, 240848767, 384303103] 159 7,
  recordedState [262111, 1048573, 21486463, 49209343, 67108351, 173762047, 294428671] 159 7,
  recordedState [262111, 1048573, 21486463, 49209343, 173762047, 294428671, 536866807] 162 7,
  recordedState [262111, 1881631, 16777183, 23752423, 49209343, 384303103] 131 7,
  recordedState [335743, 4636663, 16777183, 24412447, 33548287, 173762047] 131 7,
  recordedState [499711, 524287, 678757, 1048447, 49209343, 49451767] 118 7,
  recordedState [499711, 678757, 16777183, 22368223, 33548287, 54399391] 127 7
]

private def checkpoint29_53 : List H3Band.State := [
  recordedState [499711, 1048573, 4636663, 11184127, 33548287, 43440511, 49209343] 150 7,
  recordedState [499711, 1048573, 13599841, 32275423, 33548287, 240848767] 130 7,
  recordedState [524221, 1881631, 6799921, 67108351, 171891703, 384303103] 134 7,
  recordedState [524221, 1881631, 6799921, 171891703, 384303103, 536866807] 137 7,
  recordedState [524221, 6799921, 67108351, 171891703, 240848767, 384303103] 141 7,
  recordedState [524287, 1807543, 24922111, 49209343, 66572383, 384303103] 134 7,
  recordedState [524287, 3399961, 30106093, 33548287, 129101311, 255852511] 135 7,
  recordedState [524287, 3399961, 30106093, 33548287, 129101311, 511705021] 136 7
]

private def checkpoint29_54 : List H3Band.State := [
  recordedState [579583, 1048573, 1357513, 7995391, 33548287, 65608453] 123 7,
  recordedState [579583, 1048573, 1357513, 11184127, 31981567, 33548287, 49209343] 148 7,
  recordedState [579583, 1048573, 7995391, 49209343, 66572383, 116746117] 130 7,
  recordedState [579583, 1357513, 33548287, 49209343, 341114887] 108 7,
  recordedState [579583, 2096893, 16777183, 33554167, 49209343, 155441137, 381300223] 160 7,
  recordedState [678757, 1048573, 6799921, 22368253, 33548287, 127926013] 128 7,
  recordedState [678757, 1983103, 2096893, 24922111, 49209343] 101 7,
  recordedState [678757, 4636663, 22368223, 33548287, 49209343, 127926013] 133 7
]

private def checkpoint29_55 : List H3Band.State := [
  recordedState [678757, 13599841, 16777183, 33548287, 341114887] 110 7,
  recordedState [1048573, 2096893, 49209343, 49451767, 63963007, 347524087] 136 7,
  recordedState [1048573, 3399961, 30106093, 33548287, 246099577] 109 7,
  recordedState [1048573, 3399961, 30106093, 33548287, 492199153] 110 7,
  recordedState [1048573, 4636663, 11184127, 33548287, 49209343, 63963007, 173762047] 159 7,
  recordedState [1397761, 43440511, 67108351, 207397681] 89 7,
  recordedState [1807543, 4636663, 33548287, 65608453, 384303103] 112 7,
  recordedState [1881631, 6799921, 16777183, 30762421, 33548287] 107 7
]

private def checkpoint29_56 : List H3Band.State := [
  recordedState [3399961, 8068831, 33548287, 63963007, 240848767] 113 7,
  recordedState [3615103, 4194271, 66113041, 147214303, 384303103] 115 7,
  recordedState [4194271, 33548287, 49209343, 358532683, 365514847] 119 7,
  recordedState [4636663, 16777183, 24412447, 33548287, 310898017, 384303103] 142 7,
  recordedState [4636663, 16777183, 33548287, 43440511, 49209343, 341114887] 140 7,
  recordedState [4636663, 16777183, 33548287, 49209343, 341114887, 347524087] 143 7,
  recordedState [15053047, 67108351, 140900191, 199340671, 511705021] 123 7,
  recordedState [15053047, 140900191, 199340671, 255852511, 536866807] 125 7
]

private def checkpoint29_57 : List H3Band.State := [
  recordedState [15053047, 140900191, 199340671, 511705021, 536866807] 126 7
]

private def checkpoint29 : List H3Band.State := checkpoint29_0 ++ (checkpoint29_1 ++ (checkpoint29_2 ++ (checkpoint29_3 ++ (checkpoint29_4 ++ (checkpoint29_5 ++ (checkpoint29_6 ++ (checkpoint29_7 ++ (checkpoint29_8 ++ (checkpoint29_9 ++ (checkpoint29_10 ++ (checkpoint29_11 ++ (checkpoint29_12 ++ (checkpoint29_13 ++ (checkpoint29_14 ++ (checkpoint29_15 ++ (checkpoint29_16 ++ (checkpoint29_17 ++ (checkpoint29_18 ++ (checkpoint29_19 ++ (checkpoint29_20 ++ (checkpoint29_21 ++ (checkpoint29_22 ++ (checkpoint29_23 ++ (checkpoint29_24 ++ (checkpoint29_25 ++ (checkpoint29_26 ++ (checkpoint29_27 ++ (checkpoint29_28 ++ (checkpoint29_29 ++ (checkpoint29_30 ++ (checkpoint29_31 ++ (checkpoint29_32 ++ (checkpoint29_33 ++ (checkpoint29_34 ++ (checkpoint29_35 ++ (checkpoint29_36 ++ (checkpoint29_37 ++ (checkpoint29_38 ++ (checkpoint29_39 ++ (checkpoint29_40 ++ (checkpoint29_41 ++ (checkpoint29_42 ++ (checkpoint29_43 ++ (checkpoint29_44 ++ (checkpoint29_45 ++ (checkpoint29_46 ++ (checkpoint29_47 ++ (checkpoint29_48 ++ (checkpoint29_49 ++ (checkpoint29_50 ++ (checkpoint29_51 ++ (checkpoint29_52 ++ (checkpoint29_53 ++ (checkpoint29_54 ++ (checkpoint29_55 ++ (checkpoint29_56 ++ (checkpoint29_57)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def checkpoint35_0 : List H3Band.State := [
  recordedState [29, 15583, 16381, 24337, 49209343, 190650367, 1073733343] 120 7,
  recordedState [43, 733, 1807543, 16777183, 49209343, 2147483647, 2354998081] 137 7,
  recordedState [43, 16381, 1357513, 255852511, 1186985983, 2147477503, 2147483647, 12499172863] 183 7,
  recordedState [43, 1048573, 1357513, 33548287, 97649791, 511705021, 1186985983] 146 7,
  recordedState [43, 1807543, 49209343, 2147483647, 2354998081, 24595350277] 138 7,
  recordedState [43, 1983103, 16777183, 54399391, 347524087, 8588877823] 127 7,
  recordedState [61, 283, 6007, 44728351, 67108351, 173762047] 95 7,
  recordedState [61, 463, 5503, 4194271, 13599841, 190650367] 90 7
]

private def checkpoint35_1 : List H3Band.State := [
  recordedState [127, 283, 6007, 16381, 129101311, 970978597, 2147483647, 32749121311] 154 7,
  recordedState [127, 283, 6007, 16381, 129101311, 1023410041, 2147483647, 31071315103] 154 7,
  recordedState [127, 283, 6007, 16381, 129101311, 2147483647, 31071315103, 32749121311] 159 7,
  recordedState [127, 283, 6007, 16381, 511705021, 1032810487, 2147483647, 31071315103] 156 7,
  recordedState [127, 283, 6007, 16381, 1023410041, 1032810487, 2147483647, 15535657567] 156 7,
  recordedState [127, 283, 6007, 16381, 1032810487, 2147483647, 15535657567, 32749121311] 161 7,
  recordedState [127, 463, 16381, 4636663, 16777183, 32275423, 49209343, 63963007, 2147483647] 173 7,
  recordedState [127, 463, 16381, 4636663, 16777183, 32275423, 49209343, 2046816223] 147 7
]

private def checkpoint35_2 : List H3Band.State := [
  recordedState [127, 463, 1008607, 16777183, 33548287, 49209343, 63963007, 593492863] 155 7,
  recordedState [127, 733, 6007, 59263, 2096893, 11876377, 16777183, 2147483647] 134 7,
  recordedState [127, 733, 8191, 59263, 579583, 16777183, 49217527, 1374913543] 134 7,
  recordedState [127, 733, 31231, 59263, 579583, 16777183, 49217527, 2147483647, 5769609343] 169 7,
  recordedState [127, 5503, 225943, 524287, 4636663, 8806261] 91 7,
  recordedState [127, 6007, 59263, 2096893, 11876377, 2147483647, 24595350277] 135 7,
  recordedState [127, 6007, 59263, 2096893, 16777183, 2147483647, 17410768681] 135 7,
  recordedState [127, 6007, 1048573, 33548287, 1023410041, 1186985983, 2147483647, 3735875743] 177 7
]

private def checkpoint35_3 : List H3Band.State := [
  recordedState [127, 6007, 2096893, 11876377, 16777183, 2147483647, 22241166847] 143 7,
  recordedState [127, 6007, 33548287, 1023410041, 1186985983, 2147477503, 3735875743] 157 7,
  recordedState [127, 8191, 24337, 59263, 524287, 8806261, 33554167, 511705021, 2147483647] 167 7,
  recordedState [127, 8191, 31231, 59263, 16777183, 49217527, 2885156863, 27189397687] 156 7,
  recordedState [127, 16381, 4636663, 32275423, 49209343, 63963007, 2147483647, 15535671457] 174 7,
  recordedState [127, 16381, 4636663, 32275423, 49209343, 2046816223, 15535671457] 148 7,
  recordedState [127, 31231, 59263, 16777183, 49217527, 2147483647, 5769609343, 13594698847] 174 7,
  recordedState [127, 131071, 28922041, 33548287, 49209343, 1141697341] 119 7
]

private def checkpoint35_4 : List H3Band.State := [
  recordedState [127, 1008607, 33548287, 49209343, 63963007, 593492863, 15535671457] 156 7,
  recordedState [127, 16777183, 33548287, 49209343, 63963007, 593492863, 14943521311] 160 7,
  recordedState [283, 463, 733, 131071, 262111, 1048573, 24412447, 171891703] 123 7,
  recordedState [283, 463, 6007, 1048573, 1032810487, 2147483647, 17042530303, 32749121311] 169 7,
  recordedState [283, 463, 16381, 1048573, 1023410041, 1032810487, 2147483647, 6249586687] 164 7,
  recordedState [283, 463, 16381, 1048573, 1032810487, 2147483647, 6249586687, 32749121311] 169 7,
  recordedState [283, 463, 16381, 1023410041, 1032810487, 2147477503, 6249586687] 144 7,
  recordedState [283, 463, 16381, 1032810487, 2147477503, 6249586687, 32749121311] 149 7
]

private def checkpoint35_5 : List H3Band.State := [
  recordedState [283, 463, 262111, 1048573, 49209343, 67108351, 171891703, 190650367, 2147483647] 182 7,
  recordedState [283, 463, 262111, 49209343, 67108351, 171891703, 190650367, 2147477503] 162 7,
  recordedState [283, 733, 5503, 15990781, 49209343, 67108351, 240848767] 123 7,
  recordedState [283, 5503, 15990781, 49209343, 67108351, 384303103, 963395071, 2147483647] 175 7,
  recordedState [283, 6007, 16381, 8068831, 63463423, 970978597, 2147483647] 134 7,
  recordedState [283, 6007, 16381, 8068831, 63463423, 2147483647, 31071315103] 139 7,
  recordedState [283, 6007, 16381, 970978597, 1023410041, 2147483647, 32791732993] 150 7,
  recordedState [283, 6007, 16381, 970978597, 2147483647, 32749121311, 32791732993] 155 7
]

private def checkpoint35_6 : List H3Band.State := [
  recordedState [283, 6007, 16381, 1023410041, 2147483647, 31071315103, 32791732993] 155 7,
  recordedState [283, 6007, 16381, 2147483647, 31071315103, 32749121311, 32791732993] 160 7,
  recordedState [283, 6007, 252151, 66572383, 16374560767, 31071315103] 123 7,
  recordedState [283, 6007, 262111, 43440511, 171891703, 536866807, 2147477503, 2147483647, 4261412863] 204 7,
  recordedState [283, 6007, 129101311, 970978597, 1023410041, 2147483647, 17042530303] 162 7,
  recordedState [283, 6007, 129101311, 970978597, 2147483647, 17042530303, 32749121311] 167 7,
  recordedState [283, 6007, 129101311, 1023410041, 2147483647, 17042530303, 31071315103] 167 7,
  recordedState [283, 6007, 129101311, 2147483647, 17042530303, 31071315103, 32749121311] 172 7
]

private def checkpoint35_7 : List H3Band.State := [
  recordedState [283, 6007, 511705021, 970978597, 1032810487, 2147483647, 17042530303] 164 7,
  recordedState [283, 6007, 511705021, 1032810487, 2147483647, 17042530303, 31071315103] 169 7,
  recordedState [283, 6007, 1023410041, 1032810487, 2147483647, 15535657567, 17042530303] 169 7,
  recordedState [283, 6007, 1032810487, 2147483647, 15535657567, 17042530303, 32749121311] 174 7,
  recordedState [283, 131071, 262111, 1048573, 21486463, 24412447, 173762047] 129 7,
  recordedState [283, 262111, 1048573, 67108351, 171891703, 347524087, 6249586687] 150 7,
  recordedState [283, 262111, 49209343, 171891703, 384303103, 536866807, 970978597, 4261412863] 188 7,
  recordedState [283, 262111, 171891703, 536866807, 2147477503, 2147483647, 6249586687, 22241541631] 201 7
]

private def checkpoint35_8 : List H3Band.State := [
  recordedState [283, 8806261, 15053047, 31981567, 67108351, 2147483647, 2885156863] 158 7,
  recordedState [283, 15990781, 66113041, 384303103, 536866807, 2147483647, 7707160543] 169 7,
  recordedState [283, 16777183, 49209343, 1032814591, 2147483647, 3701848063, 17042530303] 174 7,
  recordedState [283, 49209343, 171891703, 384303103, 536866807, 2147477503, 2147483647, 4261412863, 15533746303] 236 7,
  recordedState [283, 173762047, 536866807, 11450458111, 24014159383] 122 7,
  recordedState [463, 733, 6007, 499711, 4636663, 22368253, 33548287, 2147477503, 2147483647] 173 7,
  recordedState [463, 733, 262111, 1048573, 49209343, 171891703, 294428671, 536866807, 2147483647] 187 7,
  recordedState [463, 733, 262111, 49209343, 171891703, 294428671, 536866807, 2147477503] 167 7
]

private def checkpoint35_9 : List H3Band.State := [
  recordedState [463, 5503, 13599841, 190650367, 32748867967] 97 7,
  recordedState [463, 6007, 8191, 1983103, 32275423, 593492863] 99 7,
  recordedState [463, 6007, 16381, 1048573, 255852511, 1032810487, 18843434941] 137 7,
  recordedState [463, 6007, 16381, 129101311, 255852511, 2147477503, 2147483647, 18843434941] 176 7,
  recordedState [463, 16381, 524287, 699007, 22892983, 3481559551] 107 7,
  recordedState [463, 744727, 2096893, 4636663, 16777183, 49209343, 67108351, 171891703, 2147483647] 195 7,
  recordedState [463, 4636663, 16777183, 32275423, 49209343, 63963007, 2147483647, 17042530303] 186 7,
  recordedState [463, 4636663, 16777183, 32275423, 49209343, 2046816223, 17042530303] 160 7
]

private def checkpoint35_10 : List H3Band.State := [
  recordedState [463, 16777183, 33548287, 49209343, 63963007, 593492863, 16395915391] 162 7,
  recordedState [733, 5503, 8191, 31231, 59263, 579583, 16777183, 49217527, 2147483647, 4261412863] 187 7,
  recordedState [733, 6007, 499711, 4636663, 22368253, 33548287, 970978597] 132 7,
  recordedState [733, 8191, 24337, 11725663, 16777183, 30105601, 33554167, 2147483647] 155 7,
  recordedState [733, 8191, 31231, 59263, 579583, 16777183, 49217527, 1431308287] 142 7,
  recordedState [733, 16381, 190753, 8819977, 16777183, 536866807, 653656063] 136 7,
  recordedState [733, 31231, 59263, 579583, 16777183, 2147483647, 5769609343, 12501251857] 170 7,
  recordedState [733, 59263, 579583, 16777183, 49217527, 2885156863, 4261412863, 8186019871] 180 7
]

private def checkpoint35_11 : List H3Band.State := [
  recordedState [733, 59263, 1048447, 13599841, 16777183, 21318727] 107 7,
  recordedState [733, 131071, 167863, 524221, 13599841, 2147483647, 15414321151] 141 7,
  recordedState [733, 131071, 2096893, 4636663, 2147477503, 2147483647, 7707160543, 32267297311] 189 7,
  recordedState [733, 8819977, 16777183, 536866807, 653656063, 24997799143] 139 7,
  recordedState [733, 16777183, 2354998081, 3701848063, 4232003497] 118 7,
  recordedState [5503, 8191, 31231, 59263, 579583, 49217527, 2147483647, 4261412863, 24595350277] 188 7,
  recordedState [5503, 8191, 31231, 59263, 16777183, 49217527, 4261412863, 6797349421] 160 7,
  recordedState [5503, 8191, 31231, 579583, 16777183, 49217527, 2147483647, 4261412863, 22241166847] 196 7
]

private def checkpoint35_12 : List H3Band.State := [
  recordedState [5503, 15583, 71881, 85027, 33548287, 196870111, 1073733343, 2147483647] 162 7,
  recordedState [5503, 59263, 579583, 2147483647, 8186019871, 12501251857, 24595350277] 169 7,
  recordedState [5503, 59263, 16777183, 2147483647, 8186019871, 12501251857, 13594698847] 173 7,
  recordedState [5503, 579583, 16777183, 2147483647, 8186019871, 12501251857, 22241166847] 177 7,
  recordedState [6007, 15583, 24337, 33554167, 66572383, 87068671] 108 7,
  recordedState [6007, 16381, 1048573, 129101311, 1023410041, 1073389567, 2147483647, 4261412863] 186 7,
  recordedState [6007, 16381, 1048573, 511705021, 1032810487, 1073389567, 2147483647, 4261412863] 188 7,
  recordedState [6007, 16381, 129101311, 255852511, 970978597, 9421717471] 134 7
]

private def checkpoint35_13 : List H3Band.State := [
  recordedState [6007, 16381, 129101311, 255852511, 9421717471, 31071315103] 139 7,
  recordedState [6007, 16381, 129101311, 1023410041, 1073389567, 2147477503, 4261412863] 166 7,
  recordedState [6007, 16381, 255852511, 1032810487, 9421717471, 15535657567] 141 7,
  recordedState [6007, 16381, 511705021, 1032810487, 1073389567, 2147477503, 4261412863] 168 7,
  recordedState [6007, 31231, 131071, 524221, 15052801, 1032810487, 1186985983, 2147483647] 168 7,
  recordedState [6007, 48673, 1048447, 127926013, 384303103, 2147477503, 2147483647, 7707160543] 188 7,
  recordedState [6007, 48673, 240848767, 384303103, 2147477503, 2147483647, 8588877823, 16374529663] 203 7,
  recordedState [6007, 131071, 167863, 1881631, 2096893, 384303103, 593492863, 2147477503, 2147483647] 198 7
]

private def checkpoint35_14 : List H3Band.State := [
  recordedState [6007, 131071, 167863, 2096893, 240848767, 2147477503, 2147483647, 6797347957] 180 7,
  recordedState [6007, 131071, 167863, 2096893, 240848767, 2147477503, 2147483647, 13594695913] 181 7,
  recordedState [6007, 131071, 167863, 2096893, 384303103, 593492863, 2147477503, 2147483647, 15414321151] 211 7,
  recordedState [6007, 131071, 167863, 4636663, 2147477503, 2147483647, 7707160543, 12296180551] 187 7,
  recordedState [6007, 131071, 2096893, 4636663, 2147477503, 2147483647, 7707160543, 15749578111] 191 7,
  recordedState [6007, 252151, 7995391, 66572383, 2147477503, 2147483647, 4293558271] 163 7,
  recordedState [6007, 262111, 1048573, 21486463, 347524087, 536866807, 2147483647, 18843434941] 187 7,
  recordedState [6007, 262111, 43440511, 171891703, 536866807, 2147477503, 2147483647, 4710858751] 196 7
]

private def checkpoint35_15 : List H3Band.State := [
  recordedState [6007, 499711, 4636663, 22368253, 33548287, 2147477503, 2147483647, 11120771071] 188 7,
  recordedState [6007, 579583, 1357513, 33548287, 2147477503, 2147483647, 2728926847] 160 7,
  recordedState [6007, 1048573, 1357513, 21319741, 33548287, 1186985983, 2147483647] 153 7,
  recordedState [6007, 1048573, 33548287, 116746117, 1023410041, 1186985983, 2147483647, 4261412863] 197 7,
  recordedState [6007, 1048573, 33548287, 116746117, 1186985983, 2147483647, 4261412863, 32749121311] 202 7,
  recordedState [6007, 1357513, 21319741, 33548287, 1186985983, 2147477503] 133 7,
  recordedState [6007, 7995391, 12458791, 67108351, 240848767, 384303103] 131 7,
  recordedState [6007, 33548287, 116746117, 1023410041, 1186985983, 2147477503, 4261412863] 177 7
]

private def checkpoint35_16 : List H3Band.State := [
  recordedState [6007, 33548287, 116746117, 1186985983, 2147477503, 4261412863, 32749121311] 182 7,
  recordedState [8191, 24337, 59263, 524287, 33554167, 511705021, 2236790293] 137 7,
  recordedState [8191, 31231, 59263, 579583, 49217527, 1431308287, 24595350277] 143 7,
  recordedState [8191, 31231, 59263, 16777183, 49217527, 2885156863, 4261412863, 13594698847] 180 7,
  recordedState [8191, 31231, 59263, 16777183, 2885156863, 3398674711, 12501251857] 154 7,
  recordedState [8191, 31231, 59263, 16777183, 2885156863, 12501251857, 27189397687] 157 7,
  recordedState [8191, 31231, 579583, 16777183, 49217527, 1431308287, 22241166847] 151 7,
  recordedState [15583, 16381, 24337, 49209343, 1073733343, 22115442571] 122 7
]

private def checkpoint35_17 : List H3Band.State := [
  recordedState [15583, 16381, 49209343, 190650367, 1073733343, 11563384831] 134 7,
  recordedState [16381, 190753, 8819977, 536866807, 653656063, 24595350277] 137 7,
  recordedState [16381, 225943, 6799921, 22368253, 24595350277] 103 7,
  recordedState [16381, 252151, 127926013, 2147483647, 3481559551, 7707160543] 144 7,
  recordedState [16381, 499711, 1048573, 13599841, 15053047, 516406783] 119 7,
  recordedState [16381, 524287, 529000447, 732575743, 1186985983, 7707160543] 144 7,
  recordedState [16381, 1048573, 129101311, 1073389567, 2147483647, 6249586687, 32749121311] 179 7,
  recordedState [16381, 6799921, 63963007, 240848767, 1032810487] 110 7
]

private def checkpoint35_18 : List H3Band.State := [
  recordedState [16381, 6799921, 129101311, 240848767, 2046816223, 2147483647] 143 7,
  recordedState [31231, 59263, 524221, 8806261, 16777183, 22368223, 593492863, 1073733343] 170 7,
  recordedState [31231, 59263, 16777183, 49217527, 4261412863, 5769609343, 27189397687] 169 7,
  recordedState [31231, 131071, 262111, 15052801, 1032810487, 1186985983, 2147483647, 12597568033] 188 7,
  recordedState [31231, 524221, 1357513, 2795521, 4194271, 16777183, 49217527, 1186985983] 167 7,
  recordedState [31231, 2096893, 347518231, 1186985983, 1574961151, 11450458111] 148 7,
  recordedState [48673, 1048573, 1881631, 2147483647, 8588877823, 16374529663, 18035224447] 178 7,
  recordedState [48673, 1048573, 2147483647, 8588877823, 15414321151, 16374529663, 18035224447] 191 7
]

private def checkpoint35_19 : List H3Band.State := [
  recordedState [48673, 2147477503, 8588877823, 15414321151, 16374529663, 18035224447] 171 7,
  recordedState [59263, 579583, 49217527, 2885156863, 4261412863, 8186019871, 24595350277] 181 7,
  recordedState [59263, 16777183, 49217527, 2030764543, 5769609343, 13594698847] 152 7,
  recordedState [131071, 262111, 1048573, 21486463, 43440511, 49209343, 294428671] 148 7,
  recordedState [131071, 262111, 1048573, 21486463, 49209343, 294428671, 22241541631] 157 7,
  recordedState [131071, 524221, 1881631, 13599841, 2147483647, 15749578111] 135 7,
  recordedState [131071, 524221, 13599841, 2147483647, 15414321151, 15749578111] 148 7,
  recordedState [131071, 1357513, 16777183, 89456671, 98435053, 593492863, 2147483647, 32743892101] 199 7
]

private def checkpoint35_20 : List H3Band.State := [
  recordedState [131071, 1881631, 2096893, 384303103, 593492863, 2147477503, 2147483647, 32267297311] 203 7,
  recordedState [131071, 2096893, 240848767, 2147477503, 2147483647, 6797347957, 32267297311] 185 7,
  recordedState [131071, 15053047, 49209343, 384303103, 2147483647, 6378901471, 32749121311] 183 7,
  recordedState [262111, 49209343, 171891703, 384303103, 536866807, 970978597, 4710858751] 180 7,
  recordedState [262111, 49209343, 171891703, 384303103, 536866807, 4710858751, 31071315103] 185 7,
  recordedState [262111, 54399391, 171891703, 190650367, 536866807, 2147483647, 15535657567] 182 7,
  recordedState [524221, 1357513, 16777183, 89456671, 98435053, 593492863, 2147483647, 8186956801] 199 7,
  recordedState [579583, 16777183, 49217527, 2885156863, 4261412863, 8186019871, 22241166847] 189 7
]

private def checkpoint35_21 : List H3Band.State := [
  recordedState [1048447, 16777183, 2147483647, 4232003497, 8979490381, 22241541631] 164 7,
  recordedState [1048573, 54399391, 171891703, 190650367, 536866807, 2147483647, 15533746303] 184 7,
  recordedState [1357513, 2795521, 4194271, 16777183, 49217527, 1186985983, 32743892101] 168 7,
  recordedState [1357513, 33548287, 49209343, 341114887, 1186985983, 2147483647] 150 7,
  recordedState [3399961, 30106093, 33548287, 492199153, 2147477503, 2147483647] 152 7,
  recordedState [4636663, 32275423, 49209343, 63963007, 2147483647, 15535671457, 17042530303] 187 7,
  recordedState [4636663, 32275423, 49209343, 2046816223, 15535671457, 17042530303] 161 7,
  recordedState [16777183, 2147483647, 4232003497, 4489745191, 8588877823, 22241541631] 176 7
]

private def checkpoint35_22 : List H3Band.State := [
  recordedState [49209343, 190650367, 1073733343, 11563384831, 32673935743] 141 7,
  recordedState [54399391, 171891703, 190650367, 536866807, 2147477503, 15533746303] 164 7
]

private def checkpoint35 : List H3Band.State := checkpoint35_0 ++ (checkpoint35_1 ++ (checkpoint35_2 ++ (checkpoint35_3 ++ (checkpoint35_4 ++ (checkpoint35_5 ++ (checkpoint35_6 ++ (checkpoint35_7 ++ (checkpoint35_8 ++ (checkpoint35_9 ++ (checkpoint35_10 ++ (checkpoint35_11 ++ (checkpoint35_12 ++ (checkpoint35_13 ++ (checkpoint35_14 ++ (checkpoint35_15 ++ (checkpoint35_16 ++ (checkpoint35_17 ++ (checkpoint35_18 ++ (checkpoint35_19 ++ (checkpoint35_20 ++ (checkpoint35_21 ++ (checkpoint35_22))))))))))))))))))))))

private def checkpoint41_0 : List H3Band.State := [
  recordedState [127, 6007, 1048573, 33548287, 1023410041, 1186985983, 2147483647, 3735875743] 177 7,
  recordedState [127, 6007, 1048573, 33548287, 1023410041, 1186985983, 2147483647, 478192095103] 184 7,
  recordedState [127, 6007, 1048573, 33548287, 1186985983, 2147483647, 3735875743, 523985940991] 186 7,
  recordedState [127, 6007, 33548287, 1023410041, 1186985983, 2147477503, 478192095103] 164 7,
  recordedState [127, 6007, 33548287, 1186985983, 2147477503, 3735875743, 523985940991] 166 7,
  recordedState [127, 579583, 16777183, 1374913543, 62134173823, 72152894581] 142 7,
  recordedState [283, 463, 733, 131071, 1048573, 24412447, 171891703, 549686607871] 144 7,
  recordedState [283, 463, 733, 262111, 1048573, 24412447, 171891703, 1099503239167] 146 7
]

private def checkpoint41_1 : List H3Band.State := [
  recordedState [283, 463, 733, 262111, 24412447, 171891703, 1099500093463] 126 7,
  recordedState [283, 463, 733, 1048573, 24412447, 171891703, 549686607871, 1099503239167] 167 7,
  recordedState [283, 463, 733, 24412447, 171891703, 549686607871, 1099500093463] 147 7,
  recordedState [283, 463, 131071, 262111, 1048573, 24412447, 251993236597] 124 7,
  recordedState [283, 463, 1048573, 24412447, 171891703, 393476839423, 1099503239167] 157 7,
  recordedState [283, 463, 24412447, 171891703, 393476839423, 1099500093463] 137 7,
  recordedState [283, 733, 1048573, 24412447, 171891703, 549686607871, 1988554686463] 159 7,
  recordedState [283, 131071, 24412447, 171891703, 549686607871, 711727312333] 145 7
]

private def checkpoint41_2 : List H3Band.State := [
  recordedState [283, 1048573, 24412447, 171891703, 393476839423, 1988554686463] 149 7,
  recordedState [463, 2096893, 4636663, 16777183, 49209343, 67108351, 171891703, 2147483647, 97612857343] 212 7,
  recordedState [463, 2096893, 4636663, 16777183, 49209343, 171891703, 2147483647, 97612857343, 2199006445567] 227 7,
  recordedState [733, 6007, 499711, 4636663, 22368253, 33548287, 970978597] 132 7,
  recordedState [733, 59263, 13599841, 16777183, 21318727, 1099376361463] 127 7,
  recordedState [733, 59263, 16777183, 21318727, 137422045183, 445639589887] 139 7,
  recordedState [733, 131071, 262111, 1048573, 24412447, 171891703, 274787729407] 144 7,
  recordedState [733, 8819977, 16777183, 536866807, 653656063, 24997799143] 139 7
]

private def checkpoint41_3 : List H3Band.State := [
  recordedState [733, 13599841, 21318727, 1099376361463, 1988532392257] 128 7,
  recordedState [733, 16777183, 536866807, 653656063, 24997799143, 1156052025343] 156 7,
  recordedState [5503, 15583, 71881, 85027, 33548287, 196870111, 1073733343, 2147483647] 162 7,
  recordedState [6007, 16381, 1048573, 129101311, 1073389567, 2147483647, 4261412863, 523985940991] 195 7,
  recordedState [6007, 16381, 129101311, 255852511, 9421717471, 31071315103] 139 7,
  recordedState [6007, 16381, 129101311, 1073389567, 2147477503, 4261412863, 523985940991] 175 7,
  recordedState [6007, 31231, 15052801, 1032810487, 2147483647, 68718952447, 151934205823, 274842779647] 213 7,
  recordedState [6007, 167863, 2096893, 240848767, 2147477503, 2147483647, 13594695913, 1099503239167] 204 7
]

private def checkpoint41_4 : List H3Band.State := [
  recordedState [6007, 7995391, 12458791, 67108351, 240848767, 384303103] 131 7,
  recordedState [8191, 31231, 59263, 16777183, 2885156863, 12501251857, 27189397687] 157 7,
  recordedState [8191, 31231, 2885156863, 12501251857, 27189397687, 1988532392257] 158 7,
  recordedState [16381, 190753, 536866807, 653656063, 24595350277, 1156052025343] 154 7,
  recordedState [16381, 8819977, 536866807, 653656063, 24595350277, 1600152141823] 160 7,
  recordedState [59263, 13599841, 16777183, 137422045183, 500052060511] 129 7,
  recordedState [262111, 1048573, 21486463, 49209343, 294428671, 22241541631, 1099503239167] 180 7,
  recordedState [1048573, 33548287, 97649791, 1186985983, 44482985983, 92341796863, 261992970751] 201 7
]

private def checkpoint41_5 : List H3Band.State := [
  recordedState [1357513, 2795521, 4194271, 16777183, 49217527, 32743892101, 151934205823] 175 7
]

private def checkpoint41 : List H3Band.State := checkpoint41_0 ++ (checkpoint41_1 ++ (checkpoint41_2 ++ (checkpoint41_3 ++ (checkpoint41_4 ++ (checkpoint41_5)))))

private def checkpoint47_0 : List H3Band.State := [
  recordedState [283, 463, 131071, 262111, 1048573, 24412447, 251993236597] 124 7,
  recordedState [1048573, 33548287, 1023410041, 1186985983, 2147483647, 478192095103, 6399576768511] 207 7,
  recordedState [7995391, 12458791, 67108351, 240848767, 384303103, 3224983568383] 160 7,
  recordedState [33548287, 1023410041, 1186985983, 2147477503, 478192095103, 6399576768511] 187 7,
  recordedState [33548287, 1186985983, 3735875743, 523985940991, 3224983568383, 34909394288767] 202 7,
  recordedState [33548287, 1186985983, 523985940991, 3224983568383, 60730396078207, 70368542818303] 217 7,
  recordedState [67108351, 240848767, 4617017479441, 16767550226431, 26127978463231] 174 7
]

private def checkpoint47 : List H3Band.State := checkpoint47_0

private def checkpoint51 : List H3Band.State := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint2_cert_0 :
    H3Band.checkpointCoverMany config 6 2 checkpoint2_0 checkpoint8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint2_cert :
    H3Band.checkpointCoverMany config 6 2 checkpoint2 checkpoint8 = true :=
  checkpoint2_cert_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint8_cert_0 :
    H3Band.checkpointCoverMany config 4 8 checkpoint8_0 checkpoint12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint8_cert_1 :
    H3Band.checkpointCoverMany config 4 8 checkpoint8_1 checkpoint12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint8_cert_2 :
    H3Band.checkpointCoverMany config 4 8 checkpoint8_2 checkpoint12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint8_cert_3 :
    H3Band.checkpointCoverMany config 4 8 checkpoint8_3 checkpoint12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint8_cert_4 :
    H3Band.checkpointCoverMany config 4 8 checkpoint8_4 checkpoint12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint8_cert :
    H3Band.checkpointCoverMany config 4 8 checkpoint8 checkpoint12 = true :=
  H3Band.checkpointCoverMany_join checkpoint8_cert_0 (H3Band.checkpointCoverMany_join checkpoint8_cert_1 (H3Band.checkpointCoverMany_join checkpoint8_cert_2 (H3Band.checkpointCoverMany_join checkpoint8_cert_3 (checkpoint8_cert_4))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint12_cert_0 :
    H3Band.checkpointCoverMany config 6 12 checkpoint12_0 checkpoint18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint12_cert :
    H3Band.checkpointCoverMany config 6 12 checkpoint12 checkpoint18 = true :=
  checkpoint12_cert_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_0 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_0 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_1 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_1 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_2 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_2 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_3 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_3 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_4 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_4 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_5 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_5 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_6 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_6 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_7 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_7 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_8 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_8 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_9 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_9 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_10 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_10 checkpoint23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_cert_11 :
    H3Band.checkpointCoverMany config 5 18 checkpoint18_11 checkpoint23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint18_cert :
    H3Band.checkpointCoverMany config 5 18 checkpoint18 checkpoint23 = true :=
  H3Band.checkpointCoverMany_join checkpoint18_cert_0 (H3Band.checkpointCoverMany_join checkpoint18_cert_1 (H3Band.checkpointCoverMany_join checkpoint18_cert_2 (H3Band.checkpointCoverMany_join checkpoint18_cert_3 (H3Band.checkpointCoverMany_join checkpoint18_cert_4 (H3Band.checkpointCoverMany_join checkpoint18_cert_5 (H3Band.checkpointCoverMany_join checkpoint18_cert_6 (H3Band.checkpointCoverMany_join checkpoint18_cert_7 (H3Band.checkpointCoverMany_join checkpoint18_cert_8 (H3Band.checkpointCoverMany_join checkpoint18_cert_9 (H3Band.checkpointCoverMany_join checkpoint18_cert_10 (checkpoint18_cert_11)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_0 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_0 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_1 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_1 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_2 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_2 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_3 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_3 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_4 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_4 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_5 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_5 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_6 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_6 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_7 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_7 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_8 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_8 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_9 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_9 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_10 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_10 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_11 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_11 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_12 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_12 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_13 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_13 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_14 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_14 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_15 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_15 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_16 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_16 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_17 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_17 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_18 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_18 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_19 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_19 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_20 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_20 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_21 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_21 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_22 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_22 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_23 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_23 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_24 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_24 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_25 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_25 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_26 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_26 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_27 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_27 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_28 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_28 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_29 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_29 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_30 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_30 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_31 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_31 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_32 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_32 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_33 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_33 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_34 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_34 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_35 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_35 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_36 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_36 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_37 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_37 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_38 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_38 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_39 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_39 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_40 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_40 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_41 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_41 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_42 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_42 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_43 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_43 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_44 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_44 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_45 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_45 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_46 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_46 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_47 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_47 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_48 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_48 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_49 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_49 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_50 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_50 checkpoint29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_cert_51 :
    H3Band.checkpointCoverMany config 6 23 checkpoint23_51 checkpoint29 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint23_cert :
    H3Band.checkpointCoverMany config 6 23 checkpoint23 checkpoint29 = true :=
  H3Band.checkpointCoverMany_join checkpoint23_cert_0 (H3Band.checkpointCoverMany_join checkpoint23_cert_1 (H3Band.checkpointCoverMany_join checkpoint23_cert_2 (H3Band.checkpointCoverMany_join checkpoint23_cert_3 (H3Band.checkpointCoverMany_join checkpoint23_cert_4 (H3Band.checkpointCoverMany_join checkpoint23_cert_5 (H3Band.checkpointCoverMany_join checkpoint23_cert_6 (H3Band.checkpointCoverMany_join checkpoint23_cert_7 (H3Band.checkpointCoverMany_join checkpoint23_cert_8 (H3Band.checkpointCoverMany_join checkpoint23_cert_9 (H3Band.checkpointCoverMany_join checkpoint23_cert_10 (H3Band.checkpointCoverMany_join checkpoint23_cert_11 (H3Band.checkpointCoverMany_join checkpoint23_cert_12 (H3Band.checkpointCoverMany_join checkpoint23_cert_13 (H3Band.checkpointCoverMany_join checkpoint23_cert_14 (H3Band.checkpointCoverMany_join checkpoint23_cert_15 (H3Band.checkpointCoverMany_join checkpoint23_cert_16 (H3Band.checkpointCoverMany_join checkpoint23_cert_17 (H3Band.checkpointCoverMany_join checkpoint23_cert_18 (H3Band.checkpointCoverMany_join checkpoint23_cert_19 (H3Band.checkpointCoverMany_join checkpoint23_cert_20 (H3Band.checkpointCoverMany_join checkpoint23_cert_21 (H3Band.checkpointCoverMany_join checkpoint23_cert_22 (H3Band.checkpointCoverMany_join checkpoint23_cert_23 (H3Band.checkpointCoverMany_join checkpoint23_cert_24 (H3Band.checkpointCoverMany_join checkpoint23_cert_25 (H3Band.checkpointCoverMany_join checkpoint23_cert_26 (H3Band.checkpointCoverMany_join checkpoint23_cert_27 (H3Band.checkpointCoverMany_join checkpoint23_cert_28 (H3Band.checkpointCoverMany_join checkpoint23_cert_29 (H3Band.checkpointCoverMany_join checkpoint23_cert_30 (H3Band.checkpointCoverMany_join checkpoint23_cert_31 (H3Band.checkpointCoverMany_join checkpoint23_cert_32 (H3Band.checkpointCoverMany_join checkpoint23_cert_33 (H3Band.checkpointCoverMany_join checkpoint23_cert_34 (H3Band.checkpointCoverMany_join checkpoint23_cert_35 (H3Band.checkpointCoverMany_join checkpoint23_cert_36 (H3Band.checkpointCoverMany_join checkpoint23_cert_37 (H3Band.checkpointCoverMany_join checkpoint23_cert_38 (H3Band.checkpointCoverMany_join checkpoint23_cert_39 (H3Band.checkpointCoverMany_join checkpoint23_cert_40 (H3Band.checkpointCoverMany_join checkpoint23_cert_41 (H3Band.checkpointCoverMany_join checkpoint23_cert_42 (H3Band.checkpointCoverMany_join checkpoint23_cert_43 (H3Band.checkpointCoverMany_join checkpoint23_cert_44 (H3Band.checkpointCoverMany_join checkpoint23_cert_45 (H3Band.checkpointCoverMany_join checkpoint23_cert_46 (H3Band.checkpointCoverMany_join checkpoint23_cert_47 (H3Band.checkpointCoverMany_join checkpoint23_cert_48 (H3Band.checkpointCoverMany_join checkpoint23_cert_49 (H3Band.checkpointCoverMany_join checkpoint23_cert_50 (checkpoint23_cert_51)))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_0 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_0 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_1 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_1 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_2 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_2 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_3 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_3 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_4 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_4 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_5 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_5 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_6 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_6 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_7 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_7 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_8 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_8 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_9 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_9 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_10 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_10 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_11 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_11 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_12 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_12 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_13 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_13 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_14 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_14 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_15 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_15 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_16 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_16 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_17 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_17 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_18 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_18 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_19 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_19 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_20 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_20 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_21 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_21 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_22 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_22 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_23 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_23 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_24 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_24 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_25 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_25 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_26 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_26 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_27 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_27 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_28 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_28 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_29 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_29 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_30 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_30 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_31 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_31 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_32 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_32 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_33 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_33 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_34 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_34 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_35 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_35 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_36 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_36 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_37 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_37 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_38 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_38 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_39 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_39 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_40 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_40 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_41 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_41 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_42 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_42 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_43 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_43 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_44 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_44 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_45 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_45 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_46 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_46 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_47 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_47 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_48 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_48 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_49 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_49 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_50 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_50 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_51 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_51 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_52 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_52 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_53 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_53 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_54 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_54 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_55 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_55 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_56 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_56 checkpoint35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_cert_57 :
    H3Band.checkpointCoverMany config 6 29 checkpoint29_57 checkpoint35 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint29_cert :
    H3Band.checkpointCoverMany config 6 29 checkpoint29 checkpoint35 = true :=
  H3Band.checkpointCoverMany_join checkpoint29_cert_0 (H3Band.checkpointCoverMany_join checkpoint29_cert_1 (H3Band.checkpointCoverMany_join checkpoint29_cert_2 (H3Band.checkpointCoverMany_join checkpoint29_cert_3 (H3Band.checkpointCoverMany_join checkpoint29_cert_4 (H3Band.checkpointCoverMany_join checkpoint29_cert_5 (H3Band.checkpointCoverMany_join checkpoint29_cert_6 (H3Band.checkpointCoverMany_join checkpoint29_cert_7 (H3Band.checkpointCoverMany_join checkpoint29_cert_8 (H3Band.checkpointCoverMany_join checkpoint29_cert_9 (H3Band.checkpointCoverMany_join checkpoint29_cert_10 (H3Band.checkpointCoverMany_join checkpoint29_cert_11 (H3Band.checkpointCoverMany_join checkpoint29_cert_12 (H3Band.checkpointCoverMany_join checkpoint29_cert_13 (H3Band.checkpointCoverMany_join checkpoint29_cert_14 (H3Band.checkpointCoverMany_join checkpoint29_cert_15 (H3Band.checkpointCoverMany_join checkpoint29_cert_16 (H3Band.checkpointCoverMany_join checkpoint29_cert_17 (H3Band.checkpointCoverMany_join checkpoint29_cert_18 (H3Band.checkpointCoverMany_join checkpoint29_cert_19 (H3Band.checkpointCoverMany_join checkpoint29_cert_20 (H3Band.checkpointCoverMany_join checkpoint29_cert_21 (H3Band.checkpointCoverMany_join checkpoint29_cert_22 (H3Band.checkpointCoverMany_join checkpoint29_cert_23 (H3Band.checkpointCoverMany_join checkpoint29_cert_24 (H3Band.checkpointCoverMany_join checkpoint29_cert_25 (H3Band.checkpointCoverMany_join checkpoint29_cert_26 (H3Band.checkpointCoverMany_join checkpoint29_cert_27 (H3Band.checkpointCoverMany_join checkpoint29_cert_28 (H3Band.checkpointCoverMany_join checkpoint29_cert_29 (H3Band.checkpointCoverMany_join checkpoint29_cert_30 (H3Band.checkpointCoverMany_join checkpoint29_cert_31 (H3Band.checkpointCoverMany_join checkpoint29_cert_32 (H3Band.checkpointCoverMany_join checkpoint29_cert_33 (H3Band.checkpointCoverMany_join checkpoint29_cert_34 (H3Band.checkpointCoverMany_join checkpoint29_cert_35 (H3Band.checkpointCoverMany_join checkpoint29_cert_36 (H3Band.checkpointCoverMany_join checkpoint29_cert_37 (H3Band.checkpointCoverMany_join checkpoint29_cert_38 (H3Band.checkpointCoverMany_join checkpoint29_cert_39 (H3Band.checkpointCoverMany_join checkpoint29_cert_40 (H3Band.checkpointCoverMany_join checkpoint29_cert_41 (H3Band.checkpointCoverMany_join checkpoint29_cert_42 (H3Band.checkpointCoverMany_join checkpoint29_cert_43 (H3Band.checkpointCoverMany_join checkpoint29_cert_44 (H3Band.checkpointCoverMany_join checkpoint29_cert_45 (H3Band.checkpointCoverMany_join checkpoint29_cert_46 (H3Band.checkpointCoverMany_join checkpoint29_cert_47 (H3Band.checkpointCoverMany_join checkpoint29_cert_48 (H3Band.checkpointCoverMany_join checkpoint29_cert_49 (H3Band.checkpointCoverMany_join checkpoint29_cert_50 (H3Band.checkpointCoverMany_join checkpoint29_cert_51 (H3Band.checkpointCoverMany_join checkpoint29_cert_52 (H3Band.checkpointCoverMany_join checkpoint29_cert_53 (H3Band.checkpointCoverMany_join checkpoint29_cert_54 (H3Band.checkpointCoverMany_join checkpoint29_cert_55 (H3Band.checkpointCoverMany_join checkpoint29_cert_56 (checkpoint29_cert_57)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_0 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_0 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_1 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_1 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_2 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_2 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_3 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_3 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_4 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_4 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_5 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_5 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_6 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_6 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_7 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_7 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_8 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_8 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_9 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_9 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_10 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_10 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_11 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_11 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_12 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_12 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_13 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_13 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_14 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_14 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_15 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_15 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_16 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_16 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_17 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_17 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_18 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_18 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_19 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_19 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_20 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_20 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_21 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_21 checkpoint41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint35_cert_22 :
    H3Band.checkpointCoverMany config 6 35 checkpoint35_22 checkpoint41 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint35_cert :
    H3Band.checkpointCoverMany config 6 35 checkpoint35 checkpoint41 = true :=
  H3Band.checkpointCoverMany_join checkpoint35_cert_0 (H3Band.checkpointCoverMany_join checkpoint35_cert_1 (H3Band.checkpointCoverMany_join checkpoint35_cert_2 (H3Band.checkpointCoverMany_join checkpoint35_cert_3 (H3Band.checkpointCoverMany_join checkpoint35_cert_4 (H3Band.checkpointCoverMany_join checkpoint35_cert_5 (H3Band.checkpointCoverMany_join checkpoint35_cert_6 (H3Band.checkpointCoverMany_join checkpoint35_cert_7 (H3Band.checkpointCoverMany_join checkpoint35_cert_8 (H3Band.checkpointCoverMany_join checkpoint35_cert_9 (H3Band.checkpointCoverMany_join checkpoint35_cert_10 (H3Band.checkpointCoverMany_join checkpoint35_cert_11 (H3Band.checkpointCoverMany_join checkpoint35_cert_12 (H3Band.checkpointCoverMany_join checkpoint35_cert_13 (H3Band.checkpointCoverMany_join checkpoint35_cert_14 (H3Band.checkpointCoverMany_join checkpoint35_cert_15 (H3Band.checkpointCoverMany_join checkpoint35_cert_16 (H3Band.checkpointCoverMany_join checkpoint35_cert_17 (H3Band.checkpointCoverMany_join checkpoint35_cert_18 (H3Band.checkpointCoverMany_join checkpoint35_cert_19 (H3Band.checkpointCoverMany_join checkpoint35_cert_20 (H3Band.checkpointCoverMany_join checkpoint35_cert_21 (checkpoint35_cert_22))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint41_cert_0 :
    H3Band.checkpointCoverMany config 6 41 checkpoint41_0 checkpoint47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint41_cert_1 :
    H3Band.checkpointCoverMany config 6 41 checkpoint41_1 checkpoint47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint41_cert_2 :
    H3Band.checkpointCoverMany config 6 41 checkpoint41_2 checkpoint47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint41_cert_3 :
    H3Band.checkpointCoverMany config 6 41 checkpoint41_3 checkpoint47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint41_cert_4 :
    H3Band.checkpointCoverMany config 6 41 checkpoint41_4 checkpoint47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint41_cert_5 :
    H3Band.checkpointCoverMany config 6 41 checkpoint41_5 checkpoint47 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint41_cert :
    H3Band.checkpointCoverMany config 6 41 checkpoint41 checkpoint47 = true :=
  H3Band.checkpointCoverMany_join checkpoint41_cert_0 (H3Band.checkpointCoverMany_join checkpoint41_cert_1 (H3Band.checkpointCoverMany_join checkpoint41_cert_2 (H3Band.checkpointCoverMany_join checkpoint41_cert_3 (H3Band.checkpointCoverMany_join checkpoint41_cert_4 (checkpoint41_cert_5)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkpoint47_cert_0 :
    H3Band.checkpointCoverMany config 4 47 checkpoint47_0 checkpoint51 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkpoint47_cert :
    H3Band.checkpointCoverMany config 4 47 checkpoint47 checkpoint51 = true :=
  checkpoint47_cert_0

private theorem checkpoint_impossible {P : Finset ℕ}
    (H : H3Band.Support 7 config.reserved.toFinset P)
    (hreq : ∀ p ∈ H3Band.required, p ∈ P)
    (hhi : ∀ t, 2 ≤ t → H3Band.weight (H3Band.pref P (2^t)) < config.hi)
    (htail : H3Band.TailAdequate config 7 P) : False := by
  have h2 : ∃ s ∈ checkpoint2, H3Band.Represents 7 config.reserved.toFinset (H3Band.pref P (2^2)) s := by
    refine ⟨⟨[], 7, 1⟩, ?_, H3Band.initial_represents H⟩
    decide

  have h8 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 2) htail h2 checkpoint2_cert

  have h12 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 8) htail h8 checkpoint8_cert

  have h18 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 12) htail h12 checkpoint12_cert

  have h23 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 18) htail h18 checkpoint18_cert

  have h29 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 23) htail h23 checkpoint23_cert

  have h35 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 29) htail h29 checkpoint29_cert

  have h41 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 35) htail h35 checkpoint35_cert

  have h47 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 41) htail h41 checkpoint41_cert

  have h51 := H3Band.checkpoint_stepMany H hreq hhi
    (by decide : 2 ≤ 47) htail h47 checkpoint47_cert

  simpa [checkpoint51] using h51


theorem no_candidate (R : Finset ℕ) : ¬ H3Arithmetic.Candidate R := by
  intro h
  exact checkpoint_impossible (support h) (required h) (strict_upper h) (adequate h)

end H3Assembly

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H3 := by
  exact H3Arithmetic.solve_of_no_candidate H3Assembly.no_candidate
