import OMAStatements.S_oeis_a210527

/-!
Harvey P. Dale's conjecture for OEIS A210527 (March 2016).
The finite prefix is certified by divisors and a segmented residue sieve.
For the later indices, a two-term inclusion-exclusion estimate on a translated
interval is combined with the surplus of composites in the verified prefix.
-/

namespace A210527Sieve


open Finset

def hits (c : ℕ × ℕ) (k : ℕ) : Prop := k % c.1 = c.2

instance (c : ℕ × ℕ) (k : ℕ) : Decidable (hits c k) :=
  inferInstanceAs (Decidable (k % c.1 = c.2))

def hitsCount (N : ℕ) (c : ℕ × ℕ) : ℕ :=
  ((range N).filter (fun k => hits c k)).card

def bothCount (N : ℕ) (c e : ℕ × ℕ) : ℕ :=
  ((range N).filter (fun k => hits c k ∧ hits e k)).card

def singles (N : ℕ) (cs : List (ℕ × ℕ)) : ℕ := (cs.map (hitsCount N)).sum

def pairSum (N : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: cs => (cs.map (bothCount N c)).sum + pairSum N cs

def covered (N : ℕ) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | c :: cs => (range N).filter (hits c) ∪ covered N cs

lemma mem_covered {N k : ℕ} (cs : List (ℕ × ℕ)) :
    k ∈ covered N cs ↔ k < N ∧ ∃ c ∈ cs, hits c k := by
  induction cs with
  | nil => simp [covered]
  | cons c cs ih =>
    simp only [covered, mem_union, mem_filter, mem_range, ih, List.mem_cons]
    constructor
    · rintro (⟨hk, hc⟩ | ⟨hk, d, hd, hh⟩)
      · exact ⟨hk, c, Or.inl rfl, hc⟩
      · exact ⟨hk, d, Or.inr hd, hh⟩
    · rintro ⟨hk, d, (rfl | hd), hh⟩
      · exact Or.inl ⟨hk, hh⟩
      · exact Or.inr ⟨hk, d, hd, hh⟩

lemma inter_hits (N : ℕ) (c e : ℕ × ℕ) :
    (((range N).filter (hits c)) ∩ ((range N).filter (hits e))).card = bothCount N c e := by
  unfold bothCount
  congr 1
  ext k
  simp only [mem_inter, mem_filter, mem_range]
  tauto

lemma inter_covered_le (N : ℕ) (c : ℕ × ℕ) (cs : List (ℕ × ℕ)) :
    (((range N).filter (hits c)) ∩ covered N cs).card ≤ (cs.map (bothCount N c)).sum := by
  induction cs with
  | nil => simp [covered]
  | cons e cs ih =>
    simp only [covered, inter_union_distrib_left, List.map_cons, List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add (le_of_eq (inter_hits N c e)) ih)

lemma singles_le_covered (N : ℕ) (cs : List (ℕ × ℕ)) :
    singles N cs ≤ (covered N cs).card + pairSum N cs := by
  induction cs with
  | nil => simp [singles, covered, pairSum]
  | cons c cs ih =>
    have hi := inter_covered_le N c cs
    have hu := card_union_add_card_inter ((range N).filter (hits c)) (covered N cs)
    change hitsCount N c + singles N cs ≤
      (((range N).filter (hits c)) ∪ covered N cs).card +
        ((cs.map (bothCount N c)).sum + pairSum N cs)
    change ((range N).filter (hits c)).card + singles N cs ≤ _
    omega



lemma bonferroni_for_filter (N : ℕ) (cs : List (ℕ × ℕ)) (P : ℕ → Prop) [DecidablePred P]
    (hgood : ∀ c ∈ cs, ∀ k, hits c k → ¬ P k) :
    ((range N).filter P).card + singles N cs ≤ N + pairSum N cs := by
  let ps := (range N).filter P
  let tc := covered N cs
  have hunion : ps ∪ tc ⊆ range N := by
    intro k hk
    rcases mem_union.mp hk with h | h
    · exact (mem_filter.mp h).1
    · exact mem_range.mpr ((mem_covered cs).mp h).1
  have hd : Disjoint ps tc := Finset.disjoint_left.mpr fun {k} hp hc => by
    obtain ⟨_, c, hcm, hch⟩ := (mem_covered cs).mp hc
    exact hgood c hcm k hch (mem_filter.mp hp).2
  have hu : (ps ∪ tc).card ≤ N := by simpa only [card_range] using card_le_card hunion
  have hc := card_union_of_disjoint hd
  have hl : singles N cs ≤ tc.card + pairSum N cs := singles_le_covered N cs
  change ps.card + singles N cs ≤ N + pairSum N cs
  omega

end A210527Sieve

namespace A210527Sieve

lemma single_lower (N p r : ℕ) (hp : 0 < p) (hr : r < p) :
    N / p ≤ hitsCount N (p,r) := by
  classical
  unfold hitsCount
  apply Finset.le_card_of_inj_on_range (fun i => i * p + r)
  · intro i hi
    have hn : (i + 1) * p ≤ N := (Nat.le_div_iff_mul_le hp).mp hi
    rw [Nat.add_mul, Nat.one_mul] at hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp [hits, Nat.add_mod, Nat.mod_eq_of_lt hr]
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hij)

lemma pair_upper (N p r q s : ℕ) (_hp : 0 < p) (_hq : 0 < q) (hcop : Nat.Coprime p q) :
    bothCount N (p,r) (q,s) ≤ N / (p*q) + 1 := by
  classical
  unfold bothCount
  rw [← Finset.card_range (N / (p*q) + 1)]
  apply Finset.card_le_card_of_injOn (fun i => i / (p*q))
  · intro i hi
    have hN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hN.le))
  · intro i hi j hj he
    change i / (p*q) = j / (p*q) at he
    obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
    have hmod : i % (p*q) = j % (p*q) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hi1.trans hj1.symm, hi2.trans hj2.symm⟩
    have ei := Nat.mod_add_div i (p*q)
    rw [hmod, he] at ei
    exact ei.symm.trans (Nat.mod_add_div j (p*q))

lemma pair_same_zero (N p r s : ℕ) (hne : r ≠ s) :
    bothCount N (p,r) (p,s) = 0 := by
  classical
  unfold bothCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk1,hk2⟩ := (Finset.mem_filter.mp hk).2
  exact hne (hk1.symm.trans hk2)

end A210527Sieve

namespace A210527Masks

/-- The low-order bit and its translates by p, 2p, ... up to 2^d copies. -/
def period (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let b := period p d
    b ||| (b <<< (p * 2 ^ d))

def prepare (B : ℕ) (cs : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  cs.map (fun c => (c, period c.1 (Nat.log2 (B / c.1) + 1)))

def offset (S p r : ℕ) : ℕ := (r + p - S % p) % p

def maskAcc (S : ℕ) (acc : ℕ) : List ((ℕ × ℕ) × ℕ) → ℕ
  | [] => acc
  | (c,b) :: rows => maskAcc S (acc ||| (b <<< offset S c.1 c.2)) rows

def maskFrom (B S : ℕ) (rows : List ((ℕ × ℕ) × ℕ)) : ℕ :=
  maskAcc S 0 rows % (2 ^ B)

def mask (B S : ℕ) (cs : List (ℕ × ℕ)) : ℕ := maskFrom B S (prepare B cs)

lemma period_sound (p d i : ℕ) (h : (period p d).testBit i = true) : p ∣ i := by
  induction d generalizing i with
  | zero =>
    have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    simp [hi]
  | succ d ih =>
    simp only [period, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hge, hrem⟩
    · exact ih _ h
    · have hd := Nat.dvd_add (show p ∣ p * 2 ^ d from ⟨_, rfl⟩) (ih _ hrem)
      rwa [Nat.add_sub_of_le hge] at hd

lemma offset_correct (S p r : ℕ) (hp : 0 < p) (hr : r < p) :
    (S + offset S p r) % p = r := by
  have lt := Nat.mod_lt S hp
  calc
    (S + offset S p r) % p = (S % p + (r + p - S % p)) % p := by
      rw [offset, Nat.add_mod_mod, Nat.mod_add_mod]
    _ = (r+p) % p := by congr 1; omega
    _ = r := by simp [Nat.mod_eq_of_lt hr]

lemma shifted_sound (B S p r i : ℕ) (hp : 0 < p) (hr : r < p)
    (h : ((period p (Nat.log2 (B / p) + 1)) <<< offset S p r).testBit i = true) :
    (S+i) % p = r := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q,hq⟩ := period_sound _ _ _ h.2
  have eq : i = offset S p r + p * q := by omega
  rw [eq, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  exact offset_correct S p r hp hr

lemma acc_sound (B S i : ℕ) (cs : List (ℕ × ℕ))
    (hcs : ∀ c ∈ cs, 0 < c.1 ∧ c.2 < c.1) (acc : ℕ)
    (h : (maskAcc S acc (prepare B cs)).testBit i = true) :
    acc.testBit i = true ∨ ∃ c ∈ cs, (S+i) % c.1 = c.2 := by
  induction cs generalizing acc with
  | nil => exact Or.inl h
  | cons c cs ih =>
    have hs : ∀ e ∈ cs, 0 < e.1 ∧ e.2 < e.1 := fun e he => hcs e (List.mem_cons_of_mem _ he)
    have hc := hcs c (List.mem_cons_self (a := c) (l := cs))
    rcases ih hs _ h with hit | ⟨e,he,heq⟩
    · simp only [Nat.testBit_or, Bool.or_eq_true] at hit
      rcases hit with h0 | h1
      · exact Or.inl h0
      · exact Or.inr ⟨c, List.mem_cons_self, shifted_sound B S c.1 c.2 i hc.1 hc.2 h1⟩
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, heq⟩

lemma maskFrom_prepared_sound (W B S : ℕ) (cs : List (ℕ × ℕ))
    (hcs : ∀ c ∈ cs, 0 < c.1 ∧ c.2 < c.1) (i : ℕ) (hi : i < B)
    (hit : (maskFrom B S (prepare W cs)).testBit i = true) :
    ∃ c ∈ cs, (S+i) % c.1 = c.2 := by
  simp only [maskFrom, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hit
  rcases acc_sound W S i cs hcs 0 hit with h | he
  · simp at h
  · exact he

lemma mask_sound (B S : ℕ) (cs : List (ℕ × ℕ))
    (hcs : ∀ c ∈ cs, 0 < c.1 ∧ c.2 < c.1) (i : ℕ) (hi : i < B)
    (hit : (maskFrom B S (prepare B cs)).testBit i = true) :
    ∃ c ∈ cs, (S+i) % c.1 = c.2 :=
  maskFrom_prepared_sound B B S cs hcs i hi hit

end A210527Masks

namespace A210527Bits

open Finset

def bit (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

def shape : ℕ → ℕ
  | 0 => 0
  | b + 1 => 65536 * shape b + 1

lemma shape_spec (b : ℕ) : 2 ^ (16 * b) = 65535 * shape b + 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ, pow_add, ih]
    change (65535 * shape b + 1) * 65536 = 65535 * (65536 * shape b + 1) + 1
    ring

lemma mask_eq (b : ℕ) : (2 ^ (16 * b) - 1) / 65535 = shape b := by
  rw [shape_spec]
  simp

lemma lane_split (b x : ℕ) :
    (x &&& shape (b + 1)) = x % 2 + 65536 * ((x >>> 16) &&& shape b) := by
  have hsmod : shape (b + 1) % 65536 = 1 := by
    change (65536 * shape b + 1) % 65536 = 1
    omega
  have hsdiv : shape (b + 1) / 65536 = shape b := by
    change (65536 * shape b + 1) / 65536 = shape b
    omega
  have hl : (x &&& shape (b+1)) % 65536 = x % 2 := by
    change (x &&& shape (b+1)) % 2 ^ 16 = _
    rw [Nat.and_mod_two_pow, hsmod, Nat.and_one_is_mod]
    exact Nat.mod_mod_of_dvd x (by decide)
  have hh : (x &&& shape (b+1)) / 65536 = (x >>> 16) &&& shape b := by
    rw [← Nat.shiftRight_eq_div_pow (x &&& shape (b+1)) 16, Nat.shiftRight_and_distrib]
    rw [Nat.shiftRight_eq_div_pow (shape (b+1)) 16]
    rw [hsdiv]
  have hz := Nat.mod_add_div (x &&& shape (b+1)) 65536
  rw [hl, hh] at hz
  exact hz.symm

def laneSpec (b x : ℕ) : ℕ := ∑ j ∈ range b, bit x (16 * j)

lemma lane_le (b x : ℕ) : laneSpec b x ≤ b := by
  calc
    laneSpec b x ≤ ∑ _j ∈ range b, 1 := by
      apply sum_le_sum
      intro j _
      unfold bit
      split <;> omega
    _ = b := by simp

lemma lane_succ (b x : ℕ) :
    laneSpec (b + 1) x = x % 2 + laneSpec b (x >>> 16) := by
  unfold laneSpec
  rw [sum_range_succ', Nat.add_comm (x % 2)]
  congr 1
  · apply sum_congr rfl
    intro j _
    simp only [bit, Nat.testBit_shiftRight, Nat.mul_succ, Nat.add_comm (16 * j)]
  · simp only [Nat.mul_zero, bit, Nat.testBit_zero, decide_eq_true_eq]
    split <;> omega

lemma lane_mod (b x : ℕ) (hb : b < 65535) :
    (x &&& shape b) % 65535 = laneSpec b x := by
  induction b generalizing x with
  | zero => simp [shape, laneSpec]
  | succ b ih =>
    have hsmall : laneSpec (b + 1) x < 65535 := (lane_le _ _).trans_lt hb
    have hmod : (x % 2 + 65536 * ((x >>> 16) &&& shape b)) % 65535 =
        (x % 2 + ((x >>> 16) &&& shape b) % 65535) % 65535 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, show 65536 % 65535 = 1 by decide,
        one_mul]
    rw [lane_split, hmod, ih _ (by omega), ← lane_succ, Nat.mod_eq_of_lt hsmall]

lemma sum_lanes (f : ℕ → ℕ) (b : ℕ) :
    (∑ r ∈ range 16, ∑ j ∈ range b, f (r + 16 * j)) = ∑ i ∈ range (16 * b), f i := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hh (r : ℕ) : (∑ j ∈ range (b + 1), f (r + 16*j)) =
        (∑ j ∈ range b, f (r + 16*j)) + f (r + 16*b) := sum_range_succ _ _
    simp_rw [hh]
    rw [sum_add_distrib, ih, Nat.mul_succ, sum_range_add f (16*b) 16]
    exact congrArg (fun z => (∑ i ∈ range (16*b), f i) + z)
      (sum_congr rfl fun i _ => congrArg f (Nat.add_comm i (16*b)))

def popFast (width mask : ℕ) : ℕ :=
  let b := width / 16 + 1
  if b < 65535 then
    let padded := mask % 2 ^ width
    let pattern := (2 ^ (16 * b) - 1) / 65535
    ∑ r ∈ range 16, (((padded >>> r) &&& pattern) % 65535)
  else ((range width).filter (fun i => mask.testBit i)).card

lemma popFast_eq (width mask : ℕ) :
    popFast width mask = ((range width).filter (fun i => mask.testBit i)).card := by
  unfold popFast
  dsimp only
  split
  next hb =>
    let b := width / 16 + 1
    let x := mask % 2 ^ width
    change (∑ r ∈ range 16, (((x >>> r) &&& ((2 ^ (16 * b) - 1) / 65535)) % 65535)) = _
    have hwidth : width ≤ 16 * b := by dsimp [b]; omega
    rw [mask_eq]
    calc
      _ = ∑ r ∈ range 16, laneSpec b (x >>> r) := sum_congr rfl fun r _ => lane_mod _ _ hb
      _ = ∑ i ∈ range (16*b), bit x i := by
        unfold laneSpec
        simp only [bit, Nat.testBit_shiftRight]
        exact sum_lanes (fun i => if x.testBit i then 1 else 0) b
      _ = ∑ i ∈ range width, bit x i := by
        apply eventually_constant_sum (N := width) _ hwidth
        intro i hi
        simp [bit, x, Nat.not_lt.mpr hi]
      _ = ∑ i ∈ range width, bit mask i := by
        apply sum_congr rfl
        intro i hi
        simp [bit, x, mem_range.mp hi]
      _ = _ := (card_filter _ _).symm
  next => rfl



end A210527Bits

namespace A210527Sieve

open OMA.S_oeis_a210527

structure RootPair where
  modulus : ℕ
  first : ℕ
  second : ℕ
deriving DecidableEq

def RootPair.Valid (offset : ℕ) (g : RootPair) : Prop :=
  g.modulus.Prime ∧ g.modulus < a 100 ∧ g.first < g.modulus ∧
  g.second < g.modulus ∧ g.first ≠ g.second ∧
  a (offset + g.first) % g.modulus = 0 ∧ a (offset + g.second) % g.modulus = 0

instance (offset : ℕ) (g : RootPair) : Decidable (g.Valid offset) := by
  unfold RootPair.Valid
  infer_instance

def orderedRoots (offset : ℕ) : ℕ → List RootPair → Bool
  | _, [] => true
  | lo, g :: gs => decide (lo < g.modulus ∧ g.Valid offset) && orderedRoots offset g.modulus gs

def allClasses : List RootPair → List (ℕ × ℕ)
  | [] => []
  | g :: gs => (g.modulus, g.first) :: (g.modulus, g.second) :: allClasses gs

def scale : ℕ := 100000000

def weight (p : ℕ) := scale / p + 1

structure Estimate where
  size : ℕ
  lower : ℕ
  upper : ℕ
  pairWeight : ℕ
  pairCount : ℕ

def estimate : List RootPair → Estimate
  | [] => ⟨0, 0, 0, 0, 0⟩
  | g :: gs =>
    let t := estimate gs
    ⟨2 + t.size, 2 * (scale / g.modulus) + t.lower, 2 * weight g.modulus + t.upper,
      2 * weight g.modulus * t.upper + t.pairWeight, 2 * t.size + t.pairCount⟩

lemma modulus_bounds {offset lo : ℕ} {gs : List RootPair}
    (h : orderedRoots offset lo gs = true) {c : ℕ × ℕ} (hc : c ∈ allClasses gs) :
    lo < c.1 ∧ c.1.Prime ∧ c.1 < a 100 ∧ c.2 < c.1 ∧ a (offset + c.2) % c.1 = 0 := by
  induction gs generalizing lo with
  | nil => simp [allClasses] at hc
  | cons g gs ih =>
    obtain ⟨⟨hg, hv⟩, ht⟩ : (lo < g.modulus ∧ g.Valid offset) ∧ orderedRoots offset g.modulus gs = true := by
      simpa [orderedRoots] using h
    obtain ⟨prime, small, fr, sr, _, fd, sd⟩ := hv
    simp only [allClasses, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact ⟨hg, prime, small, fr, fd⟩
    · exact ⟨hg, prime, small, sr, sd⟩
    · obtain ⟨hl,H⟩ := ih ht hc
      exact ⟨hg.trans hl, H⟩

lemma classes_composite {offset : ℕ} {gs : List RootPair} (hv : orderedRoots offset 0 gs = true)
    (c : ℕ × ℕ) (hc : c ∈ allClasses gs) (k : ℕ) (hk : 100 ≤ offset + k) (hit : hits c k) :
    ¬ (a (offset + k)).Prime := by
  obtain ⟨_, hp, hs, _, hroot⟩ := modulus_bounds hv hc
  have he : k ≡ c.2 [MOD c.1] := by
    change k % c.1 = c.2 % c.1
    rw [show k % c.1 = c.2 from hit, Nat.mod_eq_of_lt (modulus_bounds hv hc).2.2.2.1]
  have he' : offset + k ≡ offset + c.2 [MOD c.1] := (Nat.ModEq.refl offset).add he
  have hm : a (offset + k) ≡ a (offset + c.2) [MOD c.1] :=
    (((Nat.ModEq.refl 9).mul (he'.pow 2)).add ((Nat.ModEq.refl 39).mul he')).add (Nat.ModEq.refl 83)
  have hd : c.1 ∣ a (offset + k) := Nat.dvd_of_mod_eq_zero ((show a (offset + k) % c.1 = a (offset + c.2) % c.1 from hm).trans hroot)
  have hmono : a 100 ≤ a (offset + k) := by
    unfold a
    gcongr
  exact fun hprime => ((Nat.dvd_prime hprime).mp hd).elim hp.ne_one (Nat.ne_of_lt (hs.trans_le hmono))

lemma scaled_single (N p r : ℕ) (hp : 0 < p) (hr : r < p) :
    N * (scale / p) ≤ scale * (hitsCount N (p,r) + 1) := by
  have hN : N ≤ (N / p + 1) * p := by
    have hlt := Nat.mod_lt N hp
    have he := Nat.mod_add_div N p
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / p) p]
    omega
  have hQ := Nat.mul_div_le scale p
  calc
    N * (scale / p) ≤ ((N / p + 1) * p) * (scale / p) := Nat.mul_le_mul_right _ hN
    _ = (N / p + 1) * (p * (scale / p)) := Nat.mul_assoc _ _ _
    _ ≤ (N / p + 1) * scale := Nat.mul_le_mul_left _ hQ
    _ ≤ scale * (hitsCount N (p,r) + 1) := by
      rw [Nat.mul_comm _ scale]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (single_lower N p r hp hr) 1)

lemma scale_le (p : ℕ) (hp : 0 < p) : scale ≤ weight p * p := by
  have he := Nat.mod_add_div scale p
  have hl := Nat.mod_lt scale hp
  rw [weight, Nat.add_mul, Nat.one_mul, Nat.mul_comm (scale / p) p]
  omega

lemma scaled_pair (N p r q s : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    scale ^ 2 * bothCount N (p,r) (q,s) ≤ N * weight p * weight q + scale ^ 2 := by
  have hs : scale ^ 2 ≤ (weight p * weight q) * (p*q) := by
    calc
      scale ^ 2 ≤ (weight p * p) * (weight q * q) := by
        rw [pow_two]
        exact Nat.mul_le_mul (scale_le p hp) (scale_le q hq)
      _ = _ := by ring
  have h0 := Nat.mul_le_mul_left (scale^2) (pair_upper N p r q s hp hq hcop)
  rw [Nat.mul_add, Nat.mul_one] at h0
  apply h0.trans
  apply Nat.add_le_add_right
  calc
    scale^2 * (N/(p*q)) ≤ (weight p * weight q * (p*q)) * (N/(p*q)) := Nat.mul_le_mul_right _ hs
    _ = (weight p * weight q) * ((p*q) * (N/(p*q))) := Nat.mul_assoc _ _ _
    _ ≤ (weight p * weight q) * N := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = _ := by ring

lemma single_estimate (N : ℕ) {gs : List RootPair} {offset lo : ℕ}
    (h : orderedRoots offset lo gs = true) :
    N * (estimate gs).lower ≤ scale * (singles N (allClasses gs) + (estimate gs).size) := by
  induction gs generalizing lo with
  | nil => simp [allClasses, estimate, singles]
  | cons g gs ih =>
    obtain ⟨⟨_, hv⟩, ht⟩ : (lo < g.modulus ∧ g.Valid offset) ∧ orderedRoots offset g.modulus gs = true := by
      simpa [orderedRoots] using h
    obtain ⟨hp, _, hr, hs, _, _, _⟩ := hv
    have e1 := scaled_single N _ _ hp.pos hr
    have e2 := scaled_single N _ _ hp.pos hs
    have e3 := ih ht
    change N * (2 * (scale / g.modulus) + (estimate gs).lower) ≤
      scale * (hitsCount N (g.modulus,g.first) +
        (hitsCount N (g.modulus,g.second) + singles N (allClasses gs)) + (2 + (estimate gs).size))
    linarith only [e1, e2, e3]

lemma cross_estimate (N p r : ℕ) (hp : p.Prime) {gs : List RootPair} {offset lo : ℕ}
    (hlo : p ≤ lo) (h : orderedRoots offset lo gs = true) :
    scale ^ 2 * ((allClasses gs).map (bothCount N (p,r))).sum ≤
      N * weight p * (estimate gs).upper + scale ^ 2 * (estimate gs).size := by
  induction gs generalizing lo with
  | nil => simp [allClasses, estimate]
  | cons g gs ih =>
    obtain ⟨⟨hlt, hv⟩, ht⟩ : (lo < g.modulus ∧ g.Valid offset) ∧ orderedRoots offset g.modulus gs = true := by
      simpa [orderedRoots] using h
    have hd := hlo.trans_lt hlt
    have hcop := (Nat.coprime_primes hp hv.1).2 (Nat.ne_of_lt hd)
    have e1 := scaled_pair N p r g.modulus g.first hp.pos hv.1.pos hcop
    have e2 := scaled_pair N p r g.modulus g.second hp.pos hv.1.pos hcop
    have e3 := ih hd.le ht
    simp only [allClasses, List.map_cons, List.sum_cons, estimate]
    linarith only [e1, e2, e3]

lemma pair_estimate (N : ℕ) {gs : List RootPair} {offset lo : ℕ}
    (h : orderedRoots offset lo gs = true) :
    scale ^ 2 * pairSum N (allClasses gs) ≤ N * (estimate gs).pairWeight +
        scale ^ 2 * (estimate gs).pairCount := by
  induction gs generalizing lo with
  | nil => simp [pairSum, allClasses, estimate]
  | cons g gs ih =>
    obtain ⟨⟨_, hv⟩, ht⟩ : (lo < g.modulus ∧ g.Valid offset) ∧ orderedRoots offset g.modulus gs = true := by
      simpa [orderedRoots] using h
    have e1 := cross_estimate N g.modulus g.first hv.1 (Nat.le_refl _) ht
    have e2 := cross_estimate N g.modulus g.second hv.1 (Nat.le_refl _) ht
    have e3 := ih ht
    simp only [allClasses, pairSum, List.map_cons, List.sum_cons, estimate,
      pair_same_zero N _ _ _ hv.2.2.2.2.1, Nat.zero_add]
    linarith only [e1, e2, e3]

def shiftedCount (offset N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => (a (offset + k)).Prime).card

lemma uniform_bound {offset : ℕ} (N : ℕ) (hs : 100 ≤ offset) {gs : List RootPair}
    (h : orderedRoots offset 0 gs = true)
    (slope : scale ^ 2 + 2 * (estimate gs).pairWeight ≤ 2 * scale * (estimate gs).lower) :
    2 * shiftedCount offset N ≤ N + 2 * ((estimate gs).size + (estimate gs).pairCount) := by
  have hb := bonferroni_for_filter N (allClasses gs) (fun k => (a (offset + k)).Prime)
    (fun c hc k hk => classes_composite h c hc k (by omega) hk)
  change shiftedCount offset N + singles N (allClasses gs) ≤ N + pairSum N (allClasses gs) at hb
  have h0 := Nat.mul_le_mul_left (2 * scale^2) hb
  have h1 := Nat.mul_le_mul_left (2 * scale) (single_estimate N h)
  have h2 := Nat.mul_le_mul_left 2 (pair_estimate N h)
  have h3 := Nat.mul_le_mul_left N slope
  have finalBound : scale^2 * (2 * shiftedCount offset N) ≤
      scale^2 * (N + 2 * ((estimate gs).size + (estimate gs).pairCount)) := by
    linarith only [h0,h1,h2,h3]
  exact Nat.le_of_mul_le_mul_left finalBound (by decide : 0 < scale^2)

lemma count_split (m n : ℕ) : primeCount (m+n) = primeCount m + shiftedCount (m+1) n := by
  unfold primeCount shiftedCount
  simp only [Finset.card_filter]
  rw [show m+n+1 = (m+1)+n by omega, Finset.sum_range_add]

end A210527Sieve

namespace A210527Sieve

open OMA.S_oeis_a210527

def roots0 : List RootPair :=
  [⟨41, 25, 39⟩,
   ⟨43, 26, 27⟩,
   ⟨47, 30, 44⟩,
   ⟨53, 32, 52⟩,
   ⟨61, 37, 40⟩,
   ⟨71, 47, 67⟩,
   ⟨83, 0, 51⟩,
   ⟨97, 60, 65⟩,
   ⟨113, 76, 108⟩,
   ⟨131, 1, 82⟩,
   ⟨151, 95, 102⟩,
   ⟨167, 26, 81⟩,
   ⟨173, 117, 167⟩,
   ⟨179, 27, 88⟩,
   ⟨197, 2, 125⟩,
   ⟨199, 30, 32⟩,
   ⟨223, 142, 151⟩,
   ⟨227, 37, 110⟩,
   ⟨251, 170, 244⟩,
   ⟨263, 40, 131⟩,
   ⟨281, 3, 180⟩,
   ⟨307, 47, 51⟩,
   ⟨313, 201, 212⟩,
   ⟨347, 235, 339⟩,
   ⟨359, 60, 175⟩,
   ⟨367, 161, 324⟩,
   ⟨373, 39, 81⟩,
   ⟨379, 208, 293⟩,
   ⟨383, 4, 247⟩,
   ⟨397, 219, 306⟩,
   ⟨409, 44, 88⟩,
   ⟨419, 65, 210⟩]

def roots1 : List RootPair :=
  [⟨421, 272, 285⟩,
   ⟨439, 192, 389⟩,
   ⟨457, 202, 403⟩,
   ⟨461, 312, 452⟩,
   ⟨487, 76, 82⟩,
   ⟨499, 52, 110⟩,
   ⟨503, 5, 326⟩,
   ⟨523, 287, 406⟩,
   ⟨547, 355, 370⟩,
   ⟨563, 95, 276⟩,
   ⟨577, 320, 445⟩,
   ⟨593, 401, 583⟩,
   ⟨607, 67, 131⟩,
   ⟨641, 6, 417⟩,
   ⟨647, 102, 325⟩,
   ⟨653, 161, 270⟩,
   ⟨661, 273, 604⟩,
   ⟨673, 295, 598⟩,
   ⟨677, 506, 618⟩,
   ⟨691, 450, 467⟩,
   ⟨701, 523, 641⟩,
   ⟨709, 315, 626⟩,
   ⟨733, 304, 669⟩,
   ⟨739, 117, 125⟩,
   ⟨743, 502, 732⟩,
   ⟨773, 192, 319⟩,
   ⟨787, 83, 175⟩,
   ⟨797, 7, 520⟩,
   ⟨821, 202, 341⟩,
   ⟨829, 456, 645⟩,
   ⟨839, 142, 413⟩,
   ⟨853, 557, 576⟩]

def roots2 : List RootPair :=
  [⟨877, 362, 803⟩,
   ⟨911, 615, 899⟩,
   ⟨919, 511, 710⟩,
   ⟨941, 705, 859⟩,
   ⟨947, 151, 476⟩,
   ⟨967, 108, 210⟩,
   ⟨971, 8, 635⟩,
   ⟨1013, 756, 928⟩,
   ⟨1019, 813, 881⟩,
   ⟨1021, 66, 270⟩,
   ⟨1031, 273, 410⟩,
   ⟨1033, 676, 697⟩,
   ⟨1039, 483, 898⟩,
   ⟨1049, 208, 487⟩,
   ⟨1061, 69, 634⟩,
   ⟨1063, 170, 180⟩,
   ⟨1069, 470, 951⟩,
   ⟨1091, 70, 653⟩,
   ⟨1093, 455, 998⟩,
   ⟨1097, 740, 1084⟩,
   ⟨1109, 219, 516⟩,
   ⟨1123, 500, 993⟩,
   ⟨1129, 524, 977⟩,
   ⟨1151, 304, 459⟩,
   ⟨1163, 9, 762⟩,
   ⟨1181, 295, 488⟩,
   ⟨1187, 201, 586⟩,
   ⟨1201, 77, 319⟩,
   ⟨1229, 982, 1062⟩,
   ⟨1231, 807, 830⟩,
   ⟨1237, 132, 276⟩,
   ⟨1259, 1004, 1090⟩]

def roots3 : List RootPair :=
  [⟨1277, 315, 532⟩,
   ⟨1291, 85, 341⟩,
   ⟨1297, 715, 1010⟩,
   ⟨1301, 877, 1287⟩,
   ⟨1319, 212, 663⟩,
   ⟨1361, 362, 541⟩,
   ⟨1373, 10, 901⟩,
   ⟨1381, 571, 1266⟩,
   ⟨1399, 652, 1209⟩,
   ⟨1423, 792, 1101⟩,
   ⟨1439, 287, 668⟩,
   ⟨1447, 950, 975⟩,
   ⟨1459, 235, 247⟩,
   ⟨1471, 570, 1387⟩,
   ⟨1481, 98, 885⟩,
   ⟨1483, 80, 410⟩,
   ⟨1489, 167, 325⟩,
   ⟨1493, 1120, 1364⟩,
   ⟨1523, 1026, 1508⟩,
   ⟨1531, 933, 1104⟩,
   ⟨1567, 956, 1129⟩,
   ⟨1571, 101, 942⟩,
   ⟨1601, 11, 1052⟩,
   ⟨1607, 272, 795⟩,
   ⟨1613, 1205, 1479⟩,
   ⟨1619, 320, 755⟩,
   ⟨1627, 717, 1448⟩,
   ⟨1663, 91, 459⟩,
   ⟨1669, 775, 1446⟩,
   ⟨1699, 757, 1504⟩,
   ⟨1721, 455, 688⟩,
   ⟨1723, 667, 1626⟩]

def roots4 : List RootPair :=
  [⟨1741, 726, 1591⟩,
   ⟨1831, 118, 488⟩,
   ⟨1847, 12, 1215⟩,
   ⟨1867, 725, 1760⟩,
   ⟨1877, 470, 777⟩,
   ⟨1889, 1511, 1633⟩,
   ⟨1933, 1272, 1301⟩,
   ⟨1949, 1555, 1689⟩,
   ⟨1951, 105, 541⟩,
   ⟨1997, 188, 1139⟩,
   ⟨1999, 1045, 1616⟩,
   ⟨2003, 570, 761⟩,
   ⟨2011, 134, 532⟩,
   ⟨2017, 766, 1919⟩,
   ⟨2027, 1639, 1735⟩,
   ⟨2039, 483, 872⟩,
   ⟨2053, 193, 487⟩,
   ⟨2069, 293, 1082⟩,
   ⟨2087, 1489, 1985⟩,
   ⟨2089, 1163, 1618⟩,
   ⟨2099, 355, 1040⟩,
   ⟨2111, 13, 1390⟩,
   ⟨2129, 1518, 2026⟩,
   ⟨2141, 571, 852⟩,
   ⟨2143, 1306, 1547⟩,
   ⟨2153, 306, 1125⟩,
   ⟨2179, 206, 516⟩,
   ⟨2203, 1451, 1482⟩,
   ⟨2207, 524, 943⟩,
   ⟨2237, 1808, 1916⟩,
   ⟨2251, 1375, 1622⟩,
   ⟨2269, 863, 2158⟩]

def roots5 : List RootPair :=
  [⟨2297, 1545, 2279⟩,
   ⟨2333, 1751, 2133⟩,
   ⟨2339, 667, 888⟩,
   ⟨2347, 1036, 2089⟩,
   ⟨2351, 157, 1406⟩,
   ⟨2377, 1242, 1923⟩,
   ⟨2393, 14, 1577⟩,
   ⟨2417, 229, 1378⟩,
   ⟨2437, 1086, 2159⟩,
   ⟨2459, 231, 1404⟩,
   ⟨2467, 401, 417⟩,
   ⟨2503, 1310, 2023⟩,
   ⟨2549, 725, 970⟩,
   ⟨2579, 511, 1204⟩,
   ⟨2591, 1742, 2572⟩,
   ⟨2609, 324, 1411⟩,
   ⟨2617, 107, 761⟩,
   ⟨2633, 766, 985⟩,
   ⟨2647, 1005, 2520⟩,
   ⟨2657, 2101, 2323⟩,
   ⟨2659, 1236, 2305⟩,
   ⟨2663, 450, 1321⟩,
   ⟨2677, 1117, 2448⟩,
   ⟨2689, 1454, 2127⟩,
   ⟨2693, 15, 1776⟩,
   ⟨2699, 2184, 2310⟩,
   ⟨2719, 1503, 2118⟩,
   ⟨2729, 112, 1703⟩,
   ⟨2741, 726, 1097⟩,
   ⟨2753, 652, 1179⟩,
   ⟨2777, 113, 1734⟩,
   ⟨2797, 1845, 1880⟩]

def roots6 : List RootPair :=
  [⟨2833, 1533, 2240⟩,
   ⟨2861, 717, 1186⟩,
   ⟨2897, 2292, 2532⟩,
   ⟨2903, 1951, 2883⟩,
   ⟨2917, 1624, 2261⟩,
   ⟨2927, 2090, 2784⟩,
   ⟨2969, 863, 1112⟩,
   ⟨2999, 2400, 2594⟩,
   ⟨3011, 16, 1987⟩,
   ⟨3019, 339, 663⟩,
   ⟨3049, 124, 888⟩,
   ⟨3067, 166, 852⟩,
   ⟨3079, 502, 520⟩,
   ⟨3089, 2466, 2678⟩,
   ⟨3119, 445, 1630⟩,
   ⟨3121, 2060, 2097⟩,
   ⟨3137, 389, 1698⟩,
   ⟨3181, 213, 843⟩,
   ⟨3187, 303, 755⟩,
   ⟨3229, 1427, 2874⟩,
   ⟨3253, 1349, 2984⟩,
   ⟨3257, 775, 1392⟩,
   ⟨3299, 557, 1638⟩,
   ⟨3301, 1954, 2443⟩,
   ⟨3307, 1590, 2815⟩,
   ⟨3313, 1225, 3188⟩,
   ⟨3329, 2691, 2853⟩,
   ⟨3331, 121, 985⟩,
   ⟨3343, 1731, 2722⟩,
   ⟨3347, 17, 2210⟩,
   ⟨3371, 900, 1343⟩,
   ⟨3373, 248, 872⟩]

def roots7 : List RootPair :=
  [⟨3391, 1379, 3138⟩,
   ⟨3433, 506, 634⟩,
   ⟨3449, 1005, 1290⟩,
   ⟨3457, 2174, 2431⟩,
   ⟨3461, 2598, 3166⟩,
   ⟨3463, 2287, 2326⟩,
   ⟨3469, 1620, 3001⟩,
   ⟨3511, 2209, 2468⟩,
   ⟨3527, 576, 1771⟩,
   ⟨3541, 523, 653⟩,
   ⟨3557, 1016, 1351⟩,
   ⟨3559, 387, 795⟩,
   ⟨3581, 2405, 3559⟩,
   ⟨3583, 2190, 2583⟩,
   ⟨3607, 1468, 3337⟩,
   ⟨3637, 1901, 2944⟩,
   ⟨3643, 267, 943⟩,
   ⟨3671, 246, 2197⟩,
   ⟨3673, 2032, 2861⟩,
   ⟨3677, 2751, 3373⟩,
   ⟨3697, 1999, 2926⟩,
   ⟨3701, 18, 2445⟩,
   ⟨3719, 354, 2121⟩,
   ⟨3803, 358, 2173⟩,
   ⟨3823, 2526, 2567⟩,
   ⟨3833, 159, 2392⟩,
   ⟨3853, 1424, 3709⟩,
   ⟨3881, 253, 2330⟩,
   ⟨3889, 2037, 3144⟩,
   ⟨3907, 2175, 3030⟩,
   ⟨3947, 2650, 3924⟩,
   ⟨3967, 221, 1097⟩]

def roots8 : List RootPair :=
  [⟨3989, 792, 1863⟩,
   ⟨4003, 2369, 2964⟩,
   ⟨4007, 676, 1991⟩,
   ⟨4027, 452, 886⟩,
   ⟨4057, 2403, 3002⟩,
   ⟨4073, 19, 2692⟩,
   ⟨4079, 3125, 3669⟩,
   ⟨4091, 1225, 1498⟩,
   ⟨4099, 1907, 3554⟩,
   ⟨4111, 1505, 3972⟩,
   ⟨4129, 2236, 3265⟩,
   ⟨4133, 1036, 1715⟩,
   ⟨4139, 412, 2343⟩,
   ⟨4159, 1580, 3961⟩,
   ⟨4201, 2777, 2820⟩,
   ⟨4211, 1117, 1686⟩,
   ⟨4219, 2389, 3232⟩,
   ⟨4231, 1566, 4071⟩,
   ⟨4253, 3443, 3641⟩,
   ⟨4259, 697, 2138⟩,
   ⟨4271, 2988, 4126⟩,
   ⟨4273, 1890, 3803⟩,
   ⟨4289, 3395, 3749⟩,
   ⟨4349, 1031, 1864⟩,
   ⟨4357, 158, 1290⟩,
   ⟨4373, 1086, 1825⟩,
   ⟨4423, 2290, 3603⟩,
   ⟨4441, 290, 1186⟩,
   ⟨4447, 419, 1059⟩,
   ⟨4457, 1296, 1671⟩,
   ⟨4463, 20, 2951⟩,
   ⟨4519, 740, 762⟩]

def roots9 : List RootPair :=
  [⟨4547, 645, 2382⟩,
   ⟨4561, 337, 1179⟩,
   ⟨4597, 3040, 3085⟩,
   ⟨4603, 1791, 4342⟩,
   ⟨4621, 1918, 4239⟩,
   ⟨4649, 3321, 4423⟩,
   ⟨4651, 1704, 4493⟩,
   ⟨4657, 508, 1040⟩,
   ⟨4679, 3737, 4057⟩,
   ⟨4733, 3176, 4708⟩,
   ⟨4751, 1424, 1739⟩,
   ⟨4783, 705, 885⟩,
   ⟨4787, 807, 2380⟩,
   ⟨4789, 2651, 3730⟩,
   ⟨4801, 322, 1274⟩,
   ⟨4817, 598, 2609⟩,
   ⟨4831, 263, 1343⟩,
   ⟨4861, 3057, 3420⟩,
   ⟨4871, 21, 3222⟩,
   ⟨4877, 3661, 4463⟩,
   ⟨4931, 3584, 4630⟩,
   ⟨4933, 2838, 3735⟩,
   ⟨4937, 1045, 2242⟩,
   ⟨4943, 4042, 4192⟩,
   ⟨4951, 148, 1498⟩,
   ⟨4967, 710, 2597⟩,
   ⟨4973, 1505, 1806⟩,
   ⟨4987, 2416, 4229⟩,
   ⟨5003, 604, 2727⟩,
   ⟨5009, 626, 2709⟩,
   ⟨5011, 3315, 3362⟩,
   ⟨5021, 454, 2889⟩]

def roots10 : List RootPair :=
  [⟨5023, 3162, 3531⟩,
   ⟨5051, 1349, 2014⟩,
   ⟨5059, 2816, 3925⟩,
   ⟨5077, 484, 1204⟩,
   ⟨5087, 3852, 4622⟩,
   ⟨5099, 3906, 4588⟩,
   ⟨5107, 756, 942⟩,
   ⟨5113, 618, 1082⟩,
   ⟨5153, 3457, 5127⟩,
   ⟨5171, 155, 3288⟩,
   ⟨5179, 2419, 4482⟩,
   ⟨5189, 1236, 2219⟩,
   ⟨5197, 583, 1145⟩,
   ⟨5209, 217, 1515⟩,
   ⟨5231, 1566, 1917⟩,
   ⟨5237, 156, 3331⟩,
   ⟨5273, 956, 2555⟩,
   ⟨5281, 2151, 4886⟩,
   ⟨5297, 22, 3505⟩,
   ⟨5303, 4288, 4546⟩,
   ⟨5309, 1064, 2471⟩,
   ⟨5347, 877, 901⟩,
   ⟨5351, 4051, 4863⟩,
   ⟨5393, 1468, 2123⟩,
   ⟨5413, 2259, 4954⟩,
   ⟨5417, 1580, 2027⟩,
   ⟨5419, 2065, 5156⟩,
   ⟨5437, 2139, 5106⟩,
   ⟨5441, 365, 3258⟩,
   ⟨5443, 3602, 3651⟩,
   ⟨5479, 2425, 4876⟩,
   ⟨5483, 497, 3154⟩]

def roots11 : List RootPair :=
  [⟨5519, 551, 3124⟩,
   ⟨5531, 669, 3014⟩,
   ⟨5557, 2881, 4524⟩,
   ⟨5563, 3401, 4012⟩,
   ⟨5581, 2703, 4734⟩,
   ⟨5591, 3750, 5564⟩,
   ⟨5623, 2505, 4988⟩,
   ⟨5639, 950, 2805⟩,
   ⟨5653, 209, 1671⟩,
   ⟨5657, 1617, 2150⟩,
   ⟨5693, 1427, 2364⟩,
   ⟨5711, 374, 3429⟩,
   ⟨5741, 23, 3800⟩,
   ⟨5743, 171, 1739⟩,
   ⟨5779, 3022, 4679⟩,
   ⟨5801, 4745, 4919⟩,
   ⟨5839, 3308, 4473⟩,
   ⟨5849, 1163, 2732⟩,
   ⟨5851, 2163, 5634⟩,
   ⟨5857, 3168, 4637⟩,
   ⟨5861, 1242, 2661⟩,
   ⟨5869, 813, 1139⟩,
   ⟨5903, 563, 3368⟩,
   ⟨5923, 3409, 4484⟩,
   ⟨5939, 975, 2980⟩,
   ⟨5953, 2866, 5067⟩,
   ⟨5981, 1487, 2496⟩,
   ⟨5987, 4353, 5621⟩,
   ⟨6011, 4207, 5807⟩,
   ⟨6029, 569, 3446⟩,
   ⟨6037, 2849, 5196⟩,
   ⟨6047, 4055, 6019⟩]

def roots12 : List RootPair :=
  [⟨6053, 4399, 5685⟩,
   ⟨6067, 3360, 4725⟩,
   ⟨6089, 254, 3801⟩,
   ⟨6091, 340, 1686⟩,
   ⟨6121, 3521, 4636⟩,
   ⟨6131, 1628, 2455⟩,
   ⟨6163, 3648, 4565⟩,
   ⟨6203, 24, 4107⟩,
   ⟨6229, 3978, 4323⟩,
   ⟨6247, 1026, 1052⟩,
   ⟨6263, 5121, 5313⟩,
   ⟨6271, 3716, 4641⟩,
   ⟨6277, 2607, 5758⟩,
   ⟨6287, 1791, 2396⟩,
   ⟨6329, 259, 3956⟩,
   ⟨6337, 191, 1917⟩,
   ⟨6361, 4212, 4265⟩,
   ⟨6367, 2470, 6015⟩,
   ⟨6373, 3547, 4946⟩,
   ⟨6379, 3611, 4890⟩,
   ⟨6397, 3018, 5507⟩,
   ⟨6421, 421, 1715⟩,
   ⟨6491, 1966, 2357⟩,
   ⟨6521, 4372, 6492⟩,
   ⟨6529, 732, 1440⟩,
   ⟨6553, 2491, 6242⟩,
   ⟨6563, 1105, 3266⟩,
   ⟨6569, 5258, 5686⟩,
   ⟨6571, 3185, 5572⟩,
   ⟨6577, 3563, 5202⟩,
   ⟨6581, 4940, 6024⟩,
   ⟨6607, 2447, 6358⟩]

def roots13 : List RootPair :=
  [⟨6653, 803, 3628⟩,
   ⟨6689, 5416, 5728⟩,
   ⟨6709, 185, 2047⟩,
   ⟨6719, 5368, 5826⟩,
   ⟨6737, 609, 3878⟩,
   ⟨6779, 674, 3841⟩,
   ⟨6823, 2687, 6406⟩,
   ⟨6827, 1620, 2927⟩,
   ⟨6829, 2463, 6638⟩,
   ⟨6833, 5410, 5974⟩,
   ⟨6841, 249, 2027⟩,
   ⟨6871, 461, 1825⟩,
   ⟨6899, 1590, 3005⟩,
   ⟨6907, 3540, 5665⟩,
   ⟨6911, 1884, 2719⟩,
   ⟨6917, 2126, 2481⟩,
   ⟨6959, 5708, 5886⟩,
   ⟨6961, 3605, 5672⟩,
   ⟨6967, 658, 1660⟩,
   ⟨6977, 5365, 6259⟩,
   ⟨6991, 2563, 6754⟩,
   ⟨6997, 4124, 5201⟩,
   ⟨7001, 5303, 6361⟩,
   ⟨7013, 4701, 6983⟩,
   ⟨7019, 898, 3777⟩,
   ⟨7043, 1984, 2707⟩,
   ⟨7069, 360, 1992⟩,
   ⟨7109, 1010, 3725⟩,
   ⟨7127, 5297, 6577⟩,
   ⟨7159, 3118, 6423⟩,
   ⟨7187, 1306, 3481⟩,
   ⟨7193, 1104, 3687⟩]

def roots14 : List RootPair :=
  [⟨7207, 534, 1864⟩,
   ⟨7211, 2163, 2640⟩,
   ⟨7213, 3010, 6603⟩,
   ⟨7219, 1187, 1215⟩,
   ⟨7229, 5003, 7041⟩,
   ⟨7237, 1004, 1404⟩,
   ⟨7243, 396, 2014⟩,
   ⟨7253, 5182, 6902⟩,
   ⟨7283, 220, 4631⟩,
   ⟨7307, 5056, 7118⟩,
   ⟨7333, 2983, 6790⟩,
   ⟨7349, 1129, 3766⟩,
   ⟨7351, 4870, 4927⟩,
   ⟨7369, 302, 2150⟩,
   ⟨7393, 3221, 6632⟩,
   ⟨7481, 223, 4760⟩,
   ⟨7487, 1533, 3454⟩,
   ⟨7499, 1503, 3492⟩,
   ⟨7507, 4159, 5846⟩,
   ⟨7523, 5042, 7492⟩,
   ⟨7537, 385, 2123⟩,
   ⟨7541, 1890, 3133⟩,
   ⟨7547, 5385, 7189⟩,
   ⟨7549, 2725, 7336⟩,
   ⟨7559, 1272, 3763⟩,
   ⟨7583, 1375, 3676⟩,
   ⟨7589, 2139, 2916⟩,
   ⟨7591, 1120, 1406⟩,
   ⟨7643, 977, 4114⟩,
   ⟨7649, 951, 4144⟩,
   ⟨7687, 928, 1630⟩,
   ⟨7699, 4539, 5722⟩]

def roots15 : List RootPair :=
  [⟨7717, 211, 2357⟩,
   ⟨7723, 4858, 5435⟩,
   ⟨7757, 5964, 6960⟩,
   ⟨7793, 5900, 7084⟩,
   ⟨7817, 6411, 6613⟩,
   ⟨7867, 4801, 5684⟩,
   ⟨7873, 5217, 5276⟩,
   ⟨7877, 1960, 3287⟩,
   ⟨7879, 2827, 7674⟩,
   ⟨7901, 2151, 3112⟩,
   ⟨7907, 1301, 3966⟩,
   ⟨7919, 6067, 7127⟩,
   ⟨7937, 993, 4294⟩,
   ⟨7993, 5033, 5620⟩,
   ⟨8009, 2463, 2872⟩,
   ⟨8011, 3152, 7525⟩,
   ⟨8087, 1731, 3656⟩,
   ⟨8123, 738, 4673⟩,
   ⟨8147, 1877, 3550⟩,
   ⟨8171, 2447, 2996⟩,
   ⟨8191, 5008, 5909⟩,
   ⟨8219, 631, 4844⟩,
   ⟨8221, 3416, 7541⟩,
   ⟨8231, 28, 5455⟩,
   ⟨8233, 344, 2396⟩,
   ⟨8237, 998, 4489⟩,
   ⟨8243, 587, 4904⟩,
   ⟨8263, 1360, 1390⟩,
   ⟨8269, 3904, 7117⟩,
   ⟨8293, 1062, 1698⟩,
   ⟨8311, 3758, 7319⟩,
   ⟨8317, 3170, 7915⟩]

def roots16 : List RootPair :=
  [⟨8329, 3879, 7222⟩,
   ⟨8353, 4046, 7087⟩,
   ⟨8369, 428, 5147⟩,
   ⟨8377, 3711, 7454⟩,
   ⟨8387, 198, 5389⟩,
   ⟨8431, 3087, 8150⟩,
   ⟨8447, 430, 5197⟩,
   ⟨8501, 2259, 3404⟩,
   ⟨8527, 1090, 1748⟩,
   ⟨8537, 2491, 3196⟩,
   ⟨8563, 3871, 7542⟩,
   ⟨8573, 6435, 7849⟩,
   ⟨8597, 5760, 8564⟩,
   ⟨8609, 659, 5076⟩,
   ⟨8627, 1451, 4296⟩,
   ⟨8663, 616, 5155⟩,
   ⟨8677, 5540, 6025⟩,
   ⟨8693, 2005, 3786⟩,
   ⟨8699, 870, 4925⟩,
   ⟨8713, 260, 2640⟩,
   ⟨8779, 4501, 7200⟩,
   ⟨8783, 29, 5822⟩,
   ⟨8803, 4605, 7128⟩,
   ⟨8837, 7230, 7494⟩,
   ⟨8849, 7000, 7744⟩,
   ⟨8863, 495, 2455⟩,
   ⟨8867, 2725, 3182⟩,
   ⟨8887, 5287, 6558⟩,
   ⟨8893, 5681, 6172⟩,
   ⟨8923, 979, 1991⟩,
   ⟨8933, 6690, 8194⟩,
   ⟨8963, 1901, 4070⟩]

def roots17 : List RootPair :=
  [⟨8969, 856, 5119⟩,
   ⟨8971, 5947, 6010⟩,
   ⟨8999, 1482, 4513⟩,
   ⟨9001, 334, 2662⟩,
   ⟨9011, 1928, 4075⟩,
   ⟨9029, 7227, 7817⟩,
   ⟨9049, 3245, 8816⟩,
   ⟨9091, 5234, 6883⟩,
   ⟨9109, 5048, 7093⟩,
   ⟨9137, 864, 5223⟩,
   ⟨9161, 6137, 9127⟩,
   ⟨9181, 814, 2242⟩,
   ⟨9199, 4495, 7766⟩,
   ⟨9209, 7359, 7985⟩,
   ⟨9221, 6706, 8658⟩,
   ⟨9239, 7106, 8288⟩,
   ⟨9241, 203, 2873⟩,
   ⟨9283, 218, 2872⟩,
   ⟨9337, 5503, 6942⟩,
   ⟨9349, 4411, 8050⟩,
   ⟨9391, 630, 2496⟩,
   ⟨9431, 7407, 8307⟩,
   ⟨9437, 1209, 5078⟩,
   ⟨9463, 4557, 8056⟩,
   ⟨9479, 2702, 3613⟩,
   ⟨9497, 397, 5930⟩,
   ⟨9511, 4014, 8663⟩,
   ⟨9539, 2687, 3668⟩,
   ⟨9547, 6330, 6395⟩,
   ⟨9551, 6686, 9228⟩,
   ⟨9587, 7073, 8901⟩,
   ⟨9623, 2037, 4374⟩]

def roots18 : List RootPair :=
  [⟨9631, 6204, 6633⟩,
   ⟨9643, 491, 2719⟩,
   ⟨9677, 2425, 4022⟩,
   ⟨9679, 1084, 2138⟩,
   ⟨9721, 6263, 6694⟩,
   ⟨9743, 6526, 9708⟩,
   ⟨9749, 1999, 4496⟩,
   ⟨9767, 1642, 4865⟩,
   ⟨9769, 1518, 1734⟩,
   ⟨9781, 5791, 7246⟩,
   ⟨9829, 3738, 9363⟩,
   ⟨9833, 404, 6147⟩,
   ⟨9851, 6891, 9523⟩,
   ⟨9857, 7326, 9098⟩,
   ⟨9871, 4165, 8992⟩,
   ⟨9901, 300, 2996⟩,
   ⟨9923, 7323, 9211⟩,
   ⟨9931, 3865, 9372⟩,
   ⟨9941, 31, 6592⟩,
   ⟨9949, 4647, 8614⟩,
   ⟨9967, 4341, 8944⟩,
   ⟨10007, 8103, 8571⟩,
   ⟨10039, 3791, 9590⟩,
   ⟨10061, 2505, 4198⟩,
   ⟨10069, 4462, 8959⟩,
   ⟨10079, 1547, 5168⟩,
   ⟨10093, 280, 3080⟩,
   ⟨10099, 446, 2916⟩,
   ⟨10103, 7937, 8897⟩,
   ⟨10139, 2032, 4723⟩,
   ⟨10141, 6725, 6792⟩,
   ⟨10159, 5752, 7789⟩]

def roots19 : List RootPair :=
  [⟨10163, 1675, 5096⟩,
   ⟨10177, 5514, 8051⟩,
   ⟨10193, 7056, 9928⟩,
   ⟨10267, 4572, 9113⟩,
   ⟨10273, 4941, 8752⟩,
   ⟨10303, 565, 2865⟩,
   ⟨10331, 693, 6190⟩,
   ⟨10333, 5010, 8763⟩,
   ⟨10343, 6927, 10307⟩,
   ⟨10357, 3736, 10069⟩,
   ⟨10369, 981, 2471⟩,
   ⟨10427, 7215, 10159⟩,
   ⟨10429, 5329, 8572⟩,
   ⟨10433, 1954, 4997⟩,
   ⟨10453, 4345, 9588⟩,
   ⟨10457, 1087, 5880⟩,
   ⟨10487, 3245, 3742⟩,
   ⟨10501, 232, 3264⟩,
   ⟨10513, 3721, 10292⟩,
   ⟨10529, 8337, 9207⟩,
   ⟨10567, 1742, 1776⟩,
   ⟨10601, 7728, 9936⟩,
   ⟨10631, 962, 6121⟩,
   ⟨10651, 3784, 10413⟩,
   ⟨10657, 5104, 9101⟩,
   ⟨10691, 2290, 4833⟩,
   ⟨10729, 5244, 9057⟩,
   ⟨10739, 7673, 10221⟩,
   ⟨10753, 7132, 7201⟩,
   ⟨10799, 1075, 6120⟩,
   ⟨10853, 8146, 9938⟩,
   ⟨10889, 3170, 4085⟩]

def roots20 : List RootPair :=
  [⟨10891, 965, 2661⟩,
   ⟨10903, 6489, 8044⟩,
   ⟨10909, 1511, 2121⟩,
   ⟨10937, 2983, 4304⟩,
   ⟨10957, 5676, 8929⟩,
   ⟨10979, 1845, 5470⟩,
   ⟨11047, 566, 3112⟩,
   ⟨11057, 7599, 10825⟩,
   ⟨11071, 6758, 7999⟩,
   ⟨11093, 8404, 10080⟩,
   ⟨11117, 7934, 10590⟩,
   ⟨11119, 5180, 9641⟩,
   ⟨11131, 4082, 10755⟩,
   ⟨11149, 6934, 7927⟩,
   ⟨11161, 1161, 2555⟩,
   ⟨11171, 33, 7410⟩,
   ⟨11177, 3152, 4295⟩,
   ⟨11197, 1555, 2173⟩,
   ⟨11239, 6992, 7989⟩,
   ⟨11251, 1364, 2382⟩,
   ⟨11257, 463, 3285⟩,
   ⟨11261, 8435, 10329⟩,
   ⟨11273, 703, 6808⟩,
   ⟨11287, 6280, 8765⟩,
   ⟨11311, 839, 2927⟩,
   ⟨11321, 3010, 4533⟩,
   ⟨11351, 810, 6753⟩,
   ⟨11383, 7551, 7622⟩,
   ⟨11393, 9254, 9730⟩,
   ⟨11399, 1880, 5715⟩,
   ⟨11411, 2075, 5528⟩,
   ⟨11443, 6748, 8505⟩]

def roots21 : List RootPair :=
  [⟨11467, 7011, 8274⟩,
   ⟨11471, 3442, 4201⟩,
   ⟨11491, 4676, 10641⟩,
   ⟨11497, 1287, 2541⟩,
   ⟨11503, 1098, 2732⟩,
   ⟨11579, 8903, 10391⟩,
   ⟨11587, 5241, 10204⟩,
   ⟨11597, 7765, 11559⟩,
   ⟨11633, 1448, 6303⟩,
   ⟨11657, 8497, 10927⟩,
   ⟨11677, 4872, 10693⟩,
   ⟨11699, 2788, 5007⟩,
   ⟨11717, 9610, 9914⟩,
   ⟨11719, 5726, 9895⟩,
   ⟨11731, 773, 3133⟩,
   ⟨11777, 8311, 11313⟩,
   ⟨11779, 5079, 10622⟩,
   ⟨11783, 691, 7160⟩,
   ⟨11789, 1616, 6239⟩,
   ⟨11801, 2703, 5160⟩,
   ⟨11807, 1387, 6480⟩,
   ⟨11813, 34, 7837⟩,
   ⟨11821, 4202, 11555⟩,
   ⟨11827, 1951, 1987⟩,
   ⟨11831, 281, 7602⟩,
   ⟨11833, 230, 3710⟩,
   ⟨11867, 3721, 4186⟩,
   ⟨11887, 5825, 10020⟩,
   ⟨11897, 9624, 10200⟩,
   ⟨11903, 356, 7575⟩,
   ⟨11909, 9338, 10506⟩,
   ⟨11923, 5285, 10608⟩]

def roots22 : List RootPair :=
  [⟨11933, 934, 7017⟩,
   ⟨11939, 9556, 10338⟩,
   ⟨11953, 4232, 11701⟩,
   ⟨11959, 1639, 2343⟩,
   ⟨11987, 8694, 11280⟩,
   ⟨12043, 7577, 8476⟩,
   ⟨12049, 4487, 11574⟩,
   ⟨12071, 2190, 5853⟩,
   ⟨12097, 4611, 11514⟩,
   ⟨12101, 3032, 5031⟩,
   ⟨12109, 332, 3700⟩,
   ⟨12113, 3784, 4287⟩,
   ⟨12119, 2849, 5226⟩,
   ⟨12143, 3736, 4355⟩,
   ⟨12149, 9710, 10534⟩,
   ⟨12157, 7387, 8818⟩,
   ⟨12197, 2389, 5738⟩,
   ⟨12239, 3118, 5037⟩,
   ⟨12241, 1479, 2597⟩,
   ⟨12251, 8202, 12212⟩,
   ⟨12263, 2060, 6111⟩,
   ⟨12281, 1278, 6905⟩,
   ⟨12289, 6298, 10083⟩,
   ⟨12329, 2174, 6041⟩,
   ⟨12343, 5580, 10873⟩,
   ⟨12377, 241, 8006⟩,
   ⟨12409, 519, 3613⟩,
   ⟨12413, 9399, 11285⟩,
   ⟨12421, 7822, 8735⟩,
   ⟨12437, 2866, 5421⟩,
   ⟨12457, 7523, 9082⟩,
   ⟨12473, 35, 8276⟩]

def roots23 : List RootPair :=
  [⟨12479, 242, 8073⟩,
   ⟨12503, 3575, 4756⟩,
   ⟨12539, 9608, 11286⟩,
   ⟨12577, 1383, 2805⟩,
   ⟨12589, 6910, 9871⟩,
   ⟨12611, 897, 7506⟩,
   ⟨12613, 1870, 2330⟩,
   ⟨12641, 2369, 6054⟩,
   ⟨12647, 3221, 5206⟩,
   ⟨12697, 8425, 8500⟩,
   ⟨12703, 4932, 12001⟩,
   ⟨12739, 1633, 2609⟩,
   ⟨12757, 6733, 10272⟩,
   ⟨12763, 5023, 11990⟩,
   ⟨12791, 3416, 5107⟩,
   ⟨12799, 7096, 9965⟩,
   ⟨12809, 3738, 4797⟩,
   ⟨12829, 4843, 12258⟩,
   ⟨12893, 661, 7930⟩,
   ⟨12899, 3791, 4804⟩,
   ⟨12911, 3868, 4735⟩,
   ⟨12917, 1233, 7374⟩,
   ⟨12923, 8651, 12883⟩,
   ⟨12941, 1177, 7446⟩,
   ⟨12967, 4828, 12457⟩,
   ⟨12973, 5394, 11899⟩,
   ⟨13003, 5299, 12034⟩,
   ⟨13009, 6076, 11265⟩,
   ⟨13033, 7873, 9500⟩,
   ⟨13037, 9968, 11756⟩,
   ⟨13049, 665, 8030⟩,
   ⟨13093, 6183, 11270⟩]

def roots24 : List RootPair :=
  [⟨13109, 9509, 12335⟩,
   ⟨13121, 1591, 7152⟩,
   ⟨13127, 1243, 7504⟩,
   ⟨13151, 36, 8727⟩,
   ⟨13159, 2172, 2210⟩,
   ⟨13171, 7836, 9721⟩,
   ⟨13183, 1808, 2582⟩,
   ⟨13217, 10457, 11567⟩,
   ⟨13219, 7097, 10524⟩,
   ⟨13229, 2651, 6164⟩,
   ⟨13241, 1376, 7447⟩,
   ⟨13249, 7371, 10290⟩,
   ⟨13259, 1037, 7798⟩,
   ⟨13267, 4666, 13019⟩,
   ⟨13291, 4868, 12849⟩,
   ⟨13337, 10459, 11765⟩,
   ⟨13339, 6990, 10791⟩,
   ⟨13367, 1024, 7883⟩,
   ⟨13381, 8880, 8957⟩,
   ⟨13399, 1735, 2727⟩,
   ⟨13417, 6574, 11311⟩]

def seedGroups : List RootPair :=
  roots0 ++ roots1 ++ roots2 ++ roots3 ++ roots4 ++ roots5 ++ roots6 ++ roots7 ++ roots8 ++ roots9 ++ roots10 ++ roots11 ++ roots12 ++ roots13 ++ roots14 ++ roots15 ++ roots16 ++ roots17 ++ roots18 ++ roots19 ++ roots20 ++ roots21 ++ roots22 ++ roots23 ++ roots24

/-- A composite number below 116² has a prime divisor in 115!. -/
def primeTest (p : ℕ) : Bool :=
  if p ≤ 115 then decide p.Prime
  else decide (p < 13456 ∧ p.gcd (Nat.factorial 115) = 1)

lemma primeTest_sound (p : ℕ) (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split at h
  next => exact of_decide_eq_true h
  next hsmall =>
    obtain ⟨hp, hg⟩ := of_decide_eq_true h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hfactor : p.minFac ≤ 115 := by
      by_contra! hlarge
      have hh : 13456 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (show 116 ≤ p.minFac by omega) 2
      omega
    have hq := Nat.minFac_prime (by omega : p ≠ 1)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hfactor)
    rw [hg] at hd
    exact hq.not_dvd_one hd

def quickValid (g : RootPair) : Prop :=
  primeTest g.modulus = true ∧ g.modulus < a 100 ∧ g.first < g.modulus ∧
    g.second < g.modulus ∧ g.first ≠ g.second ∧
    a (0 + g.first) % g.modulus = 0 ∧ a (0 + g.second) % g.modulus = 0

instance (g : RootPair) : Decidable (quickValid g) := by unfold quickValid; infer_instance

def quickRoots : ℕ → List RootPair → Bool
  | _, [] => true
  | lo, g :: gs => decide (lo < g.modulus ∧ quickValid g) && quickRoots g.modulus gs

lemma quick_sound (lo : ℕ) (cs : List RootPair) :
    quickRoots lo cs = true → orderedRoots 0 lo cs = true := by
  induction cs generalizing lo with
  | nil => intro _; rfl
  | cons g gs ih =>
    simp only [quickRoots, orderedRoots, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨hlo, hprime, hrest⟩, hgs⟩
    exact ⟨⟨hlo, primeTest_sound _ hprime, hrest⟩, ih _ hgs⟩
lemma seed_valid : orderedRoots 0 0 seedGroups = true := by
  apply quick_sound
  decide +kernel
lemma seed_mods (c : ℕ × ℕ) (hc : c ∈ allClasses seedGroups) : 0 < c.1 ∧ c.2 < c.1 := by
  have h := modulus_bounds seed_valid hc
  exact ⟨h.1, h.2.2.2.1⟩

lemma seed_nonprime (c : ℕ × ℕ) (hc : c ∈ allClasses seedGroups) (k : ℕ) (hk : 100 ≤ k)
    (hit : k % c.1 = c.2) : ¬ (a k).Prime := by
  simpa only [Nat.zero_add] using classes_composite seed_valid c hc k (by simpa only [Nat.zero_add] using hk) hit

end A210527Sieve

namespace A210527Sieve

lemma seed_estimates :
    scale ^ 2 + 2 * (estimate seedGroups).pairWeight ≤ 2 * scale * (estimate seedGroups).lower ∧
    (estimate seedGroups).size + (estimate seedGroups).pairCount ≤ 1250000 := by
  decide +kernel

end A210527Sieve

namespace A210527Sieve

open OMA.S_oeis_a210527

def finiteCount (i : ℕ) : ℕ :=
  ((Finset.range i).filter (fun k => (a k).Prime)).card

def finiteUpperStep (i d : ℕ) : ℕ :=
  if 1 < d ∧ d < a i ∧ a i % d = 0 then 0 else 1

def finiteState (i upper : ℕ) : Prop :=
  finiteCount i ≤ upper ∧
  ∀ n : ℕ, 886 ≤ n → n < i → 2 * primeCount n < n + 1

lemma finiteInitial : finiteState 0 0 := by
  constructor
  · simp [finiteCount]
  · omega

lemma finiteStateStep {i upper d : ℕ} (st : finiteState i upper)
    (ok : i < 886 ∨ 2 * (upper + finiteUpperStep i d) < i + 1) :
    finiteState (i + 1) (upper + finiteUpperStep i d) := by
  have hincr : finiteCount (i + 1) ≤ finiteCount i + finiteUpperStep i d := by
    unfold finiteCount
    rw [Finset.range_add_one (n := i), Finset.filter_insert]
    by_cases hp : (a i).Prime
    · rw [if_pos hp]
      have hi : i ∉ (Finset.range i).filter (fun k => (a k).Prime) := by simp
      rw [Finset.card_insert_of_notMem hi]
      have hd : ¬ (1 < d ∧ d < a i ∧ a i % d = 0) := by
        rintro ⟨hd, hsmall, hmod⟩
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
      simp [finiteUpperStep, hd]
    · simp [hp]
  have hnew : finiteCount (i+1) ≤ upper + finiteUpperStep i d :=
    hincr.trans (Nat.add_le_add_right st.1 _)
  refine ⟨hnew, fun n hn hni => ?_⟩
  by_cases hlt : n < i
  · exact st.2 n hn hlt
  · have heq : n = i := by omega
    subst n
    change 2 * finiteCount (i+1) < i + 1
    omega

/-- Read one claimed factor from the low 16 bits. An absent or invalid factor counts
as a possible prime; every true prime is therefore included in the upper count. -/
def finiteBlock : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, upper, _ => some upper
  | len+1, i, upper, packed =>
    let upper' := upper + finiteUpperStep i (packed % 65536)
    if i < 886 ∨ 2 * upper' < i + 1 then
      finiteBlock len (i+1) upper' (packed / 65536)
    else none

lemma finiteBlockSound (len i upper packed result : ℕ)
    (st : finiteState i upper) (ev : finiteBlock len i upper packed = some result) :
    finiteState (i + len) result := by
  induction len generalizing i upper packed with
  | zero =>
    simp [finiteBlock] at ev
    simpa [← ev] using st
  | succ len ih =>
    simp only [finiteBlock] at ev
    split at ev
    next h =>
      have hs := finiteStateStep (d := packed % 65536) st h
      rw [show i + (len + 1) = (i + 1) + len by omega]
      exact ih (i+1) (upper + finiteUpperStep i (packed % 65536)) (packed / 65536) hs ev
    next => contradiction


lemma finiteTo128 : finiteState 128 86 :=
  finiteBlockSound 128 0 0 0xc5002f00000000002900000000004700ad000000000000002b002b000000e300000071002900000035000000000097003d00000000003d000000000097000000000000002f0000000000b300000000003500000053008300a7002900000000002f007100000000000000000000002b002b000000470029006100000000000000000061000000000000000000000000000000350053000000000000004700000000002f000000000000003d00290000003d000000000000000000350000002f00000000002b002b00290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 86 finiteInitial (by decide +kernel)

lemma finiteTo256 : finiteState 256 156 :=
  finiteBlockSound 128 128 86 0x610097000000000000005300a7017f0097000000290000002b002b00000000000000000000015b00000000002f00c7002900c700000000000000000000003d00000071003d018d002f005300000000000000830139003501a30047017b000000b300000000002901c901390000002b002b000000000000000000a701b700350000002900a300000000002f0000000000000000011900000000000000000167000000000000002f00fb0000000000ad00530000000000000029016f0000003d00350061002b002b00000000000000df0000000000290000000000000000000000df000000000000002f0000000000000053000000830107000000000000 156 finiteTo128 (by decide +kernel)

lemma finiteTo384 : finiteState 384 220 :=
  finiteBlockSound 128 256 156 0x530000000000000000000000000000000000df002f0000002b002b000000000029000000df00000000036d000000a7002f0133000000610223013300290000004700350000000000000000003d00830000003d033500ad015b000000e300000000007100000053004700000000002b002b00290287016f000000c500000241030500000035000002c500000000002900000000000000000000018d000002dd0107007100000053000000000035000002a10000017b0000000000ad00000000020b00000029002b00000000003d0047002f00000000023300000000029501a50029028d0000000000b30000002f003500830000000000470061000000000000 220 finiteTo256 (by decide +kernel)

lemma finiteTo512 : finiteState 512 283 :=
  finiteBlockSound 128 384 220 0x3970000003501f7000002a500000000000002e70000002b002b00530199000000fb00000047000000e300290000049d04190000000001a3040f000000000000000000000000002900830000004700000000042d00000000002f00530000003d00ad000001190000047f0000002b002b04450175002f01cd000002b300290061007100b302410000000000000000000000000000000000000029000000000000000000c7000000c700000000000000000035004700fb002f01670000028100000053002b002b017500000407000000290000002f00000097003500470251000000000000009700c500000029000000000000000001b70000017f000000b30000 283 finiteTo384 (by decide +kernel)

lemma finiteTo640 : finiteState 640 339 :=
  finiteBlockSound 128 512 283 0xad003504250000005301b7017f002b002b00c702c500b300000000000000000000000002a50000018d00350000002900000000000001f3002f00000083000002950000000000000000002902a100df00000000002f00c5000000000000003d00df017b002b002b0000025100350053000000000000000003550000000000000029056505bf01e70000000001070119004701e70035002f00710000002903550000009700000000000001f3006100530097002f000000610047002b002b05510000000000000000000000000167000004fd002900000035003d00a70000003d046902bd00000000031d00c50000002904550000002f00ad0000 339 finiteTo512 (by decide +kernel)

lemma finiteTo768 : finiteState 768 392 :=
  finiteBlockSound 128 640 339 0x7e1000000000029048b07d300000000002b002b03f5065300710000000000000000002f0000005300fb0000006100b30119003504490061025f00830029002f0000000002e70000000000000000000006cd074b00000000002900350000000000e3065b00c5002b002b00000000003d03970000003d0000004703ad0000018d002f000000000097000004090000002900a701a50000016f00000000002f000000470000000000000000002900000000000000a304090000025f0071002b002b000002dd003506bb000001330053052700000133000001c9023301070083002f0029044305770000003d00000000003d0000033d000000000061002f0029 392 finiteTo640 (by decide +kernel)

lemma finiteTo896 : finiteState 896 445 :=
  finiteBlockSound 128 768 392 0x16f003d01670000003d002f00000923002b002905c900000000000000530035000000000515002f00000000000007f7000003130000008300710000000002e308dd019900a701c900290000009702e3000000000000085d0000009700000047003501190029002b002b0000006100a3023301390000006100000000003d00000000003d002f0047003500c70000000000000000000000df00000029000000000000028d03fb000000df020b00ad000004cf000000000029036d0000002b002b000000530000002f064700350000058f00e300c50000000000830071017500000000002f0000000000000167002900000685003501cd003d0000017f003d0000 445 finiteTo768 (by decide +kernel)

lemma finiteTo1024 : finiteState 1024 496 :=
  finiteBlockSound 128 896 445 0x29024100000000000000e3002f002b002b0000003d007101f7051100290097000000350a5704eb00a30000009700000083044500fb00530000025104630000000000470000000000c500350a49002f00b300290347007103cb00000469000005a70000002b002b0000002f000000290000017b030500530000031300000000000000000000061f003d00000035003d042d05a7000000000000000000e30000089f06230029000000000061002f000000000295003500000000002b002b03f50029000000000000002f00b30000010700470083022300a700000000005300000000000000000000000001990000000001a30223055d00290047040f02410000 496 finiteTo896 (by decide +kernel)

lemma finiteTo1152 : finiteState 1152 549 :=
  finiteBlockSound 128 1024 496 0x13900000000000000000029002b002b0000000002b3013907cd003d01670000003d00000000002900000053061f000000610000002f000000000000000005d5000000000a7501c9000001a500000035002f00c5000001f300000000002905fb0000002b002b018d000003b30ab500000000000000710035002904eb0000000003fd09850000044900a70815000000000053002f003d000003c7003d00000000000001b7000000000000000000000029000004cd00470000002b002b000001e70000000000000641017b0029008301a30053000007cf000000df0000004708330035000002dd092b006100df015b00ad002f0061000000a700c705f300c702c5 549 finiteTo1024 (by decide +kernel)

lemma finiteTo1280 : finiteState 1280 602 :=
  finiteBlockSound 128 1152 549 0x13304b10000015b0133002b002b078d003500000029000001b7002f029500000000016f0083003d00000000003d0000002900470000002f003500a7000000fb00000000005300000427094900000000036d007100000a63000001cd04270000002b002b00610029000000c70cf100610000000002330000002f0035000000000737002900530000000000000577000000000071002f0a130047000000000175003d00350000003d00a7000000000000000000000000002b00290b2d000000c500470000000000830ac1000003c70251000000fb0029002f0000000000000000000000a30035000008290053044300000097002f0000000000ad0000017f0097 602 finiteTo1152 (by decide +kernel)

lemma finiteTo1408 : finiteState 1408 660 :=
  finiteBlockSound 128 1280 602 0x2f092f0000099b002b002b0000000000e300000000004700000000002f00290000083f000004a305bf000000000000055d003d00c5015b003d00290035050b08cb01cd000000000000000004d5000000000000000005d5000000a70000002b002b0000003500000107000000000000002900000cb500000000002f004700000d2b02bd00b30000000000000029000002c50000020b01f70000000000a300530000006100470035000001a3003d00000071003d002b002b01990000002f0000008300290000000000c5085f0000003500970000078d0000002f00000000002902a500000000000003fd0d790000028105150000033d000000000000025f00b3 660 finiteTo1280 (by decide +kernel)

lemma finiteTo1536 : finiteState 1536 713 :=
  finiteBlockSound 128 1408 660 0x1a5002f0b11002b002b000000a700000000038f000000000083040f000000610000085100000035002901f704d500000761000001b705f300000000100f003d0a9f00000029000000fb0ffb018d016700000053000000a300000000002b002b002f0000000000000035089b000000df064d00000000049d02e70029000000e30000000000000e170047000000000071003500530097002900b3000000000000047f002f0139020b089b00000223065b0000002b002b0000003d00830407002f0000000000000000000000000029007100000035035500000c9d000000c70f0d00610000000000000029006100a7004700000000000000000053003500000119 713 finiteTo1408 (by decide +kernel)

lemma finiteTo1664 : finiteState 1664 763 :=
  finiteBlockSound 128 1536 713 0x2b002b00000071031305d100a30083046900000000000000000000000003ad000000000000002f02a1000007eb002900000000000000000761050b00000c2f0047002f0000003d04550029003d003500000d8d0287002b002b07cf00000000000000610167047f0047000001f303cb0097000002e30000031d00000241000000290000002f0000000004fd06cd0ceb0035000002510133011900a700290133002f103f05c900c50053028d002b002b00830000000000000035000000001087003d000005cb003d000000000000004700000029079d00000000000000ad000001f3002f085f00000053000001e7002900000000042d004701e70035 763 finiteTo1536 (by decide +kernel)

lemma finiteTo1792 : finiteState 1792 813 :=
  finiteBlockSound 128 1664 763 0x11fb002b002b00290000000000830233002f000000350000017f000001390a8500c501c904a30000004702dd002f00000000013900000000009700000029074b00000000000000970000067f00000000004700fb031300350029002b003d044300530a1f01a30000128f03050000002f07eb0ad902c500000d0f040900000035015b059f000000ad0551002f00000029000000000000000010250061000000df0053000000610000000000290000002b002b000000c5004700b30c41000000a7003505b30000000000000071002f0000003d10730000003d000000000000004700290000000000fb002f00ad0000062311690000049d00000000000000290000 813 finiteTo1664 (by decide +kernel)

lemma finiteTo1920 : finiteState 1920 861 :=
  finiteBlockSound 128 1792 813 0x2b002b146f007100000097004700000029002f005300610035000000000175006105510e3503fb000000c500ad00000000018d00470000000010b10133025f003501a3000000290000000001070aed064700b3002f002b002b0000000000000000002900000000003d0119030510fd002f0000000002a5073700000000020b0167003500e300000000000002b3000000ad00000aed03350029004700000000000000000449000000830035002b002b0000002f00290000000000531115000000c7004700c70347000000a300b3002f000005d1000000000061038f003d08bd018d003d0000000000710029003503ad0000000000000000000000530000016f 861 finiteTo1792 (by decide +kernel)

lemma finiteTo2048 : finiteState 2048 910 :=
  finiteBlockSound 128 1920 861 0x2b003503b302c5005303c705bf0000000004cf0f3100000047002900000e59000000a70071000015290851000001e709c700c7000000ad0000002f01f70000000013bb00350511022300000000000000290000002b002b0000000000fb00610e710000007100b3000000000029003d0fa70000003d02e70bc30000082700470335052700a300000000000000000000020b0000000000c5002f011901a5000000000029023300470000002b002b003500000000002f01a500000ce5000000290b5703cb072701b700000175000002a10000000003f5003506530000040f000000df000000000000003d00000281003d00fb00df0029002f0949000000000000 910 finiteTo1920 (by decide +kernel)

lemma finiteTo2176 : finiteState 2176 965 :=
  finiteBlockSound 128 2048 910 0x3d0d810edb00350029000000c50000000000000000000016db017f000001a3002f0053002901cd0000000000e3003514a1161900df000001190000002f00a30000007100000000153d10a30000000002dd002b002b000000000029000000000a8100470000083f1511067f0e87028d00350a9f000000290000003d0000002f003d0071000003fd059f004700000000017b00610a6100000035002f0061000000c5000000000000002b002b002900000000000000a7000000000000000000e301390000000000000029015b00000000000000ad0000000000000035002f00000000000004cf0c310000009700b3079f00470000003d0000002f003d00000029 965 finiteTo2048 (by decide +kernel)

lemma finiteTo2304 : finiteState 2304 1017 :=
  finiteBlockSound 128 2176 965 0x33d017f0000002f00000000003d0061000000290000005300611147000000000d87002f00000000000003550000002908f90035017500000000055d0000000000000000000000470000028700000000002b002b0b650000152500350000029500710000002900a70119000000000047000008050000000000ad134900530b11002900000000003d01070000003d000001c90000028d008300000000003500000071000000c7002b002b02e700000097058f01670000002904cd0d13005300000000002f0035018d000000000000013300610029004701330000006100ad002f04250dff0000017b0000000007cd0a8b000000000449025100000083002b002b 1017 finiteTo2176 (by decide +kernel)

lemma finiteTo2432 : finiteState 2432 1059 :=
  finiteBlockSound 128 2304 1017 0xd81000000fb0119002f000015670000000005a7015b00c7003d00c70029003d00b30000000000000000004706b90000005300000dfd00000029064700000bb70000031d05a7188f0000002f0061002b002b0047107b006101b7000008830035000011c300df002f020b000001a5002900530653000000df000003b30fa30071009700ad00000035016f0029000000970083003d195b0000003d00b30000000000000000002b002b002f00000000065b102b02e300000281004701f700000071002902e3002f000000350f290167000000000d87000000530a6100000029000000470000015b0000000002a1000003fd00350a8b0083000000a3002b002b0000 1059 finiteTo2304 (by decide +kernel)

lemma finiteTo2560 : finiteState 2560 1106 :=
  finiteBlockSound 128 2432 1059 0x25f0223036d000014990000000000470000000005f3039701f30000017f000000350199003d002900ad003d02a50313002f00e300b3004700a7000000000233000000290000058f003507f7002b002b0000009701e700000000000006230000009700000000092f0133000015f7000000fb000000000000002901070000175d025f00000000079f1999003500c5002f01c90000002900000000017b0047003d04b1002b002b00000000002f0000040714bd003500000db706cd0c11000005fb1aad00000047000008690029000006a317f30833000000000000000000710a7519cf00000e7500290ce502c5002f00830000000000350000002b002b00000000 1106 finiteTo2432 (by decide +kernel)

lemma finiteTo2688 : finiteState 2688 1149 :=
  finiteBlockSound 128 2560 1106 0x1aa700c5017f006100000035000000fb00610c110000002f00710047000000000000010700970000050b00000335015b0029002f16e5003d03470000049d0053000007550641000012b5002b0029000005650971000000000000000004451c2b000003050000000005fb000000a3000000000000002f0241000002bd00000053004700290083000000c7000000c70000002f000005d500000000000012d10029002b002b01f300df0047003d018d0000003d0d851367003500df00710000074b0000000000ad0515006100a7041901b70dff002f0029000001a3000003cb003504a3000000530a1f008302810000002f002900000000002b002b0071040f0000 1149 finiteTo2560 (by decide +kernel)

lemma finiteTo2816 : finiteState 2816 1199 :=
  finiteBlockSound 128 2688 1149 0xceb01330029000001a50133000000350000000016070335002f000000000000000001a5000000a30000000000000000000000530000003500000029003d0b6f07e1003d00610000002b002b106900610000000000b300290000002f0000015b00000000004707d3040900ad00e300c50000000001cd002f003500fb00a700830e5d04d50000000000000463002902bd0000040903ad0000005300000000002b002b0455000016d90029016f00000000138b00001d7d003d002f0d0f003d00001aff00000000013900000000000000ad00000000002f0a85005300000139002915cd003500000000000000a70000061f08830047002b002b0d01002900000167 1199 finiteTo2688 (by decide +kernel)

lemma finiteTo2944 : finiteState 2944 1253 :=
  finiteBlockSound 128 2816 1199 0x33d000000000000000000000000002900ad04490071016700fb03470000017f1aab0e7100000000050b000003cb00a703fb000002951da50000003502870000002f02330029002b002b00000053003d0000020b0071000000000000002f000000290035016f000000b30ad9139d00000047000000ad09a30083028d15b50000000000610000000000000c9d00531f490000000004fd002900001741002b002b0000000000350000000005bf05d50000000000290d01000003fb002f179500000000003d00000000003d0000003500000000134500000047044300e3008300000000000000000000002901b7000000000000002b002b0071000000c7002f0047 1253 finiteTo2816 (by decide +kernel)

lemma finiteTo3072 : finiteState 3072 1296 :=
  finiteBlockSound 128 2944 1253 0x5300b30000017f00610000017500000000073700e305c9002900ad12fd0000000000000035002f000000df0047000001670071000007cf0000000000df11f50053002f002b002b000000000000002905f30f43003d00000bc3003d0000010701751693020b00350000002900c7000000c7007100000000015b1c2d03c7000000000923002f01e700000fd90d8d00350000018d00001feb0000002b002b03b3002901190000005302a1000000000cb51ca5000002811733000000470029040f0061000000000000009700610000003d00350000003d00830000000002e704a300a3002f00c50053025103f5000000b3002b0029000000000035017b0000002f 1296 finiteTo2944 (by decide +kernel)

lemma finiteTo3200 : finiteState 3200 1341 :=
  finiteBlockSound 128 3072 1296 0xa7000000000029031d0000002f00000047000000000cf10000000019ab04450000002900000000002f00000000127d000000000be900000047207d006116e10000002b002b00610000139f0000000000350000000000000029005305b31f4b003d089f0000003d0000002f00830f3101a300000029000008330d3f000007cd035500001d75002f00b3000003fd0000007100350fef158f002b002b0133004700001bf701330355009700290a671edd03c70000000000ad00000035022301f30000025f00000029002f0000016f0000008301190000064d0233003d042d048b003d04fd002f05510000000002e3002b002b01cd00000000065b000000290061 1341 finiteTo3072 (by decide +kernel)

lemma finiteTo3328 : finiteState 3328 1387 :=
  finiteBlockSound 128 3200 1341 0x2bd02a5017b0000031300001229002f0029003503b301991393000000470000017f00b3051116cf000000000029000005d10000052700000000000000000000002b002b000004cf016702a100000053002f0000003503050000000000ad00000000002900c50083000009f5002f00710119003d04cf03970000006100350029055100470061016f00001541000000fb000000a70000002b002b000000b302950000000023590000062300470000002f04630000002902dd0469078d0bfb003500ad0000000000000923002f00000000002913071ce1000001a501cd000000c700e300c70641003502810000002b002b000000000053000006a3000000000000 1387 finiteTo3200 (by decide +kernel)

lemma finiteTo3456 : finiteState 3456 1432 :=
  finiteBlockSound 128 3328 1387 0x470053003d0d03017f0577085f00a30000178d02bd0035109d0029000004cd00000175000000000000036d00fb000000000000164f00290000028d020b002b002b000000a712fd000000000097201d00c7002f00c700000305000017230000008301670ac1004700530000002907610a49000000000175003d0c6d0000003d00350000000000000029000000710047092b0000002b002b00000a39000005cb011900000e5d0000003500000427170f002f00a700000d1300611393000000290427006100830000041900000071000000c5000006bb038f00000029000001f704430139000000000000002b002b00000000002f004706cd003d024100000000 1432 finiteTo3328 (by decide +kernel)

lemma finiteTo3584 : finiteState 3584 1475 :=
  finiteBlockSound 128 3456 1432 0x3500000c0700000071003d00ad0827003d00000000000000000000002f00970000000000290c2f19b101a3000002870dfd065300610000002f1003002b002b00290035000000c518e5004701f3020b0000000000001afb01cd008300530000028d000000a70000139f0035000003ad00000047000000290985002f17e904cd09f50000003d000000e3003d000005bf00000029002b002f00fb000014b1079d04070000083f000000000071003500df0000000000001d4b01e70c7300b3008300df005301e700000029018d1c1300000515000000350000002f00c5023300000000000000290000002b002b0000016f0000015b002f0061010700001421003d 1475 finiteTo3456 (by decide +kernel)

lemma finiteTo3712 : finiteState 3712 1517 :=
  finiteBlockSound 128 3584 1475 0x20b9002f0035031d08290737015b017b005300000000003d00000000003d002f0000017f000000710000085f003500291c190000089b00fb0000002b002b04b101cd0000042d1d9f000000290000000000c5000000830047000007eb00000000002f0000130d02a100000000000000350139006101a5005315430167002f1813002900000000013900000000109d01a5002b002b02230035000004190029038f00000000000019fd00ad08cb03350000000002810d2d005300830a490047002f07cf00c7250700c700710000000004eb00b300291b3105110035002f02dd040f0c0700000047002b002b00000000002900000000000000a70000000000001343 1517 finiteTo3584 (by decide +kernel)

lemma finiteTo3840 : finiteState 3840 1565 :=
  finiteBlockSound 128 3712 1517 0x29002f01a30000017f01190b99016f00470000000000000000000000000000003d000002e3003d0053042500000035000000c702e30029002b015b0000000000000071002f10b1000017c90083000000000029040900350a750000018d2737002f0000000000000053067f299b0a13024100000727000000001b6b0000040900a3025f033d000000290175002b002b1cb5016700001d870035003d00000047003d002f002900a70000000000000061008310c100000000006100c50000002f00350000000000472665124728750053044500000000013312b50029000000000097002b002b0000010729110000009700000000187f0029000000000000 1565 finiteTo3712 (by decide +kernel)

lemma finiteTo3968 : finiteState 3968 1609 :=
  finiteBlockSound 128 3840 1565 0x3f51ee300b3000002a10000002900000251050b013918b90000003500000047000000710000020b058f0de7002f003d000000c5003d002b002b03fb00a307e100fb002900df0ac1002f0000000000000000044313c30f6b00ad00a7003500290bfb00710e570000000000000000047f04690e3b02950000024113eb02b3204d00000000003500000000002f002b002b0a630000002903cb02a5000005150000000000000000002f003d00000047003d00291a51009700000000000008cb0000217300970053003500a7000026cb0000099b0000000002c5000001c900000ce30000002b002b0029002f00000000003500b30000000005a7006108f91a7b0000 1609 finiteTo3840 (by decide +kernel)

lemma finiteTo4096 : finiteState 4096 1643 :=
  finiteBlockSound 128 3968 1609 0x4700000fe90000061f00a700000000002f2a890029017b2b7b0b990035028d03c7017f0107233301a50e87002f10872303002b002b0053003d00c50dd5003d008301a5003501c9000000290000179f00000000015b14e70000000000000b2d20a108bd01f30029006100000000002f013300610233005300a700000cb90071000001f700970035002b002b0c6d004725cd00970a310000031300000029040f252700000083000000c700fb000000350000003d000002a50029000001cd0000017b0000000005fb016f0653002f000000000000035504d5000001070053002b002b01a300000000002f000003c70029003500ad0047065b095900e30139 1643 finiteTo3968 (by decide +kernel)

lemma finiteTo4224 : finiteState 4224 1694 :=
  finiteBlockSound 128 4096 1643 0xa9f0029000000350119017f00000000050b002f18d900c7000000c706cd0029000000b3000000002e2d005300000223002b002b00e300000dd50083134f00000000018d003d03970035003d0175000007cd000000290097019900000071000000000000009702c50000052700000000002900470000000000000edb00001d53042d000000df002b002b08bd0000000000530000000004a300ad0000007100830175025101cd002900000000000000000061002f0000000006b9055d0000003d10af0029003d00e3000000000000002f005300000000000000470035002b002b031300000000183b05d5000000000dc701f3000000a300000029000000ad 1694 finiteTo4096 (by decide +kernel)

lemma finiteTo4352 : finiteState 4352 1747 :=
  finiteBlockSound 128 4224 1694 0xe3013300000000000000350029000011fb26ef01b701070000034700c5000002dd006100000000002905bf0061002b002b0035008300970000002f000000ad00000000005301c9000004250000036d003d00000000002f000000002ab9002900000000094908050000000021b32ba91f010000003500000000002914b72f5100000000002b002b000001390000000000000445018d0000002f000000350d2b013900ad00000000000018d903b300a300290000002f038f00000071004701a3064100000000048b0000003d00290000003d0d2d000000000000002b002b0035000000000047083f000000532eb100610000137b0000002f000000000755 1747 finiteTo4224 (by decide +kernel)

lemma finiteTo4480 : finiteState 4480 1797 :=
  finiteBlockSound 128 4352 1747 0xfbb0000000000000000009716cf0000020b0000004700000029091d01e70000130d002f01cd017f00c500000000002b002b0d7900290000003500530047002f02e7033505510000079f00ad000000000000000000fb092b000004430000003d00350061003d000008dd00290061000000a70427000000000000000000000000002f0000002b0029248500c7000000c7000000000083041900000071002f01a30053003504070000011900000000000000000000000000df00000397002900b3000000000000025f00df0035017b000004492597000019790029002b002b002f00530b110000046904fd0463016f000002410000000000002f6f002f17630000 1797 finiteTo4352 (by decide +kernel)

lemma finiteTo4608 : finiteState 4608 1836 :=
  finiteBlockSound 128 4480 1797 0xc705112263059f002f00df01cd017f0233000000000071000001390805000000470029002f13eb01990083002b002b013901b7000000000000000000e30029000000000de5281b0000029502c502a5000000000053088300b3000007f7000002e300000035002f0000003d08330251003d000000290000000014b7000000000199002b002b00471e130cf10035008300290407005301f70755000005cb0000006109c7000015b504cf00610000004703cb0000000001c9007100002327000000fb0000002f002900000000031d0035015b00b3224b04cf002b002b00002615002f0029003d00ad0000003d202d00002f110000000000350071005300970000 1836 finiteTo4480 (by decide +kernel)

lemma finiteTo4736 : finiteState 4736 1885 :=
  finiteBlockSound 128 4608 1836 0x326f003d0047028d0053002f02bd016f0167000017b30000279b00000061000000000000008300350000002b00290000000000000071127d00000000064d0000000000a71b65000000290000002f0035000000000000000000000000000000fb0000000000000000002f004700b302a5169300000aed003d000001a3003d0029002b002b04cd0000008333d300ad000000350047048b000000000029000000c504550000000001330000002f0cb9005326dd00000000000000350aed187f0000040f000016e1002f000005d100000097002913430000002b002b00000097006103ad13df000005270061000000290053003d000002b3003d0047003500c70347 1885 finiteTo4608 (by decide +kernel)

lemma finiteTo4864 : finiteState 4864 1930 :=
  finiteBlockSound 128 4736 1885 0x290000000000b3003d1e2b0000003d0035007100c500000000015b0577008302bd00000000201b002b002b017b00000000002f0a9f00290c4100df29c3000000000305040932a70445000000df002f000000290000000001a3006100000a81000000530061000000000000000000c7000000c703130047000000351ebb002b002b003d3209000000290000000005d1002f033d031d00ad0000000000000685009700530029011901b70000002f009700000107000001c900000d3f0035000007d300003491000034bb00fb00001d3900000a61002b002b00000029004700a30000000000350000036d015b16a9002f000000b3007100290d790000003d0000 1930 finiteTo4736 (by decide +kernel)

lemma finiteTo4992 : finiteState 4992 1966 :=
  finiteBlockSound 128 4864 1930 0x15f7025f0029059f0000017f000000350053002f003d000000003623000001c9002b002b00000000000000710047002f0a6301330000003502e700290000011910a30000152500000199000007f704a30053000000470029000003c70000282119b500fb089f0ce30241007100970000002f00000175002b002b0097000021fb00a7025f01cd00b3003d16a90029003d01a5006100000fbb000000000061073700350139000034af002901a506a305110295000011d1005301390047000000001307000018eb03fb01750000002b002b00000a8b000004b102c500000425002915670035088300002d9d002f1cb700a733eb04eb115f00530000 1966 finiteTo4864 (by decide +kernel)

lemma finiteTo5120 : finiteState 5120 2009 :=
  finiteBlockSound 128 4992 1966 0x230900000000000000000053020b0000000000830029004731f7002f00000061003d0000002b002b13570000000027b3016f12df015b377500a700000d8d0047003501670097000000000029000000712e030097000021a10e170d0f002f06bb0000018d000000290035000000000f7f005301cd01190083002f002b002b1c8b0000040f00000000000000c5000000710000000003c7000007cf003d00290469003d0000004700a701f700351f39000000530000000000000029002f0000000031db000001b7055d049d000000470000002b002b00fb002f00ad285d0a8b1fff006102a100c700001c3d00000000002900000bc328c101990000020b00000463 2009 finiteTo4992 (by decide +kernel)

lemma finiteTo5248 : finiteState 5248 2049 :=
  finiteBlockSound 128 5120 2009 0x2f002902a529e90000000000830000000001190000009700002383000000290295002b002b0000042d0035003d04d523b1003d00000139000000b31ec100000000002f0000049d03b300000139000000000061002900c700a719b10061002f000039e50053179500000000003511c3002900fb0b51036d002b002b39bf00ad00001c550c312b6f00470b6506530347000000000035000003fd038f1025275f002f34f1123100290a1f0233003d2e19004700000000152b21d70000002f000000000029099b000020b100530251002b002b0000000000350000078d00000000017b00ad07cd00000000000000000107142100000a7500c5002900001877002f 2049 finiteTo5120 (by decide +kernel)

lemma finiteTo5376 : finiteState 5376 2094 :=
  finiteBlockSound 128 5248 2049 0x3fd042500000047000000a700291a3f0000017f1b4100000053000001990000002b002b00ad01f7002900000000003509a3000000000000003d00000923003d02330119002f00000000000001a5000009a304a30000003500e3000028bd002902511433000001a5000000830047000014b100000000002b002b0029187700530000000002a1002f00ad0071039702b30061031d00470107003500611bd700000000002f0223000005a702e3076100000029003d2e930000003d000011a70053003502230f0d1ec1000000710029002b00df01330000000003350133000000fb00000000002f000011a700a7000000000ce500000000000000000047050b0000 2094 finiteTo5248 (by decide +kernel)

lemma finiteTo5504 : finiteState 5504 2138 :=
  finiteBlockSound 128 5376 2094 0x83055d02870071000000000061002f042700df04690029003503cb0000002b002b000000e300000000002f000000ad0000002900000000139d00000000044900002ae3003d0000018d003d000000000047016f000001b711150035000000002027038f0083000000290000002f067f03470053002b002b0047000000fb015b01e7003500290000002f000001e70000086901c90b5104070000145900a7000004fd0000309500000071000000001a2112d1048b00000000076100290565003d00000577003500a300c7002b002b00610bb7000000b30029005332ad147500470107000020c3002f007100000035000001cd0000000000970000000000000000 2138 finiteTo5376 (by decide +kernel)

lemma finiteTo5632 : finiteState 5632 2179 :=
  finiteBlockSound 128 5504 2138 0xd81000000000000115900000000036d002f000017631f39033d06b9002b002b002907cf0071005307270000017f0000138b0000004700c7030500c700290000017b065b0035000005f300610bb700a7003d002f0061003d079d031d004700830000000000003037000000000133002f00000029002b19ab00000aa90000000000a30923040700350107000000530029000000e30d1300000c1100000737000000000000000002bd0000000002810035002f0a3101f321e50000009700a700000000004700290071002b002b002f2c93003d05fb0443000001cd013900000000002900c5020b000000fb0047024101a3003500000000000018fd115f050b0000 2179 finiteTo5504 (by decide +kernel)

lemma finiteTo5760 : finiteState 5760 2220 :=
  finiteBlockSound 128 5632 2179 0xa700710000003500b304cf116927af00000d87017f00000047002b002b0ce500000000000011d1103f0029000000003f0d000000000419002f00a300001a21004700710233002900351e1300000db700000000002f000000830000003d00e30b6f003d00001b2f000000000e5900a7002b002b000000000000000000290e710053035507eb00fb00610000009700000000006117a5002f0029009722bd000002a1040f136700470355000000001b310000002f0a1312af0ad9016f1afb0000082700000000002b002b000001a300290623010700ad003d00000035003d000011050000007100530000002900c504fd00000241002f020b1391008300000000 2220 finiteTo5632 (by decide +kernel)

lemma finiteTo5888 : finiteState 5888 2257 :=
  finiteBlockSound 128 5760 2220 0x1c91b2f0061013300000035000000610000000008cb00ad002b002b0000002f0071000000470e57000000000000018d13f300350029000001f7002f089b0000064106a32f270f9506b900000000102500290083000001cd05d538ff04090097007100c5000006bb003d03cb0097002b002b061f00350000000000ad002f048b09f5224f03f5002900000047000000b3042d019900000000002f005300350000177b00290000016700c7000000c701193ae5004710870829000000000000000026350000002b002b015b0b5700e30000006106850000144d0029002f018d00350281003d0dff0000003d0199000000000c1100fb0029002f0000000000002195 2257 finiteTo5760 (by decide +kernel)

lemma finiteTo6016 : finiteState 6016 2298 :=
  finiteBlockSound 128 5888 2257 0x3d0000002f00e30029230b00000000017510030000002b002b00c7000000c7002f0fa74297094900b3000003f5017f009700000000003502c50dfd05510029380500610727156b0db7017b0061005300001ab10000000000000029000000350000002f00001e4d3f410000002b002b0000079f003d00000000003d07e1002f0000000000df0000230b0000405d00530029398b0000004700e3000000000000003500b302e7000001a3251900290000000000a702870000000002a5000001e7002f002b002b00000035166f000000c5000003c71fff03fb00000233002f01190511002900001e7101b704cd1073003d00000000003d0295015b000000470029 2298 finiteTo5888 (by decide +kernel)

lemma finiteTo6144 : finiteState 6144 2339 :=
  finiteBlockSound 128 6016 2298 0x1c900530000002f08f90000003d04a300970029002b002b02bd000000001169003504eb000008cb05d10ceb29872a2f00000000000000000463000000b300002fe7005300c5008300290000000000000c9d004707550000031d01f3007101b705650035002900000000002b002b033500003659164f3fcd05b3004701190000003d000005f3003d12c100350000000005b3158f000009f51eef002900710000000000000455002f00530000000000a300003161000000290000000000ad0000002b002b0000064d059f0000003501f3000000a702e3000000c502a5016f0a490047000002e30000005337c9002919b5000005c900350d01179f003d00fb0000 2339 finiteTo6016 (by decide +kernel)

lemma finiteTo6272 : finiteState 6272 2387 :=
  finiteBlockSound 128 6144 2339 0x29000000000061000000000000000025f9002b002b00a7003d00000029000000000000003500000a49000002bd002f000000000000004700001999000000000083015b0cb500000000002f003500c50000002914990000183b000000530047019900ad00000000002b002b000000290241047f10fd09710f29007100000ab50000000000a7259f00000000002f003500c7003d0000016f13f900fb005303fd0133285b00290000002f02810119000033250d0100000035019900710000002b002900b3004700ad00610000046902dd07db00e3000033ad00df0000000039dd013900833b9f00000000002f00470000000000000000002900350e7500000000 2387 finiteTo6144 (by decide +kernel)

lemma finiteTo6400 : finiteState 6400 2426 :=
  finiteBlockSound 128 6272 2387 0xc710a303fd00ad002900e30035002b002b002f4177022300470623003d031d00a3003d0029031300000bcb0305002f000014bd00a700000061000000000000004700610000095901191b590000003519cf017b0000122b00000029010703ad01a30eef002b002b083f00ad01c917c9002f00000000002901b70000000000003577000000000251254b065b002f0000074b000004b1003d099b0000003d0000064d04d509c700470000000000290000375d0000005300000035002b002b2d71000000000bfb0a5700290000042d002f0000009700b300710000008302330000003500000851000008bd002f2c170000016700000053000000000061017b 2426 finiteTo6272 (by decide +kernel)

lemma finiteTo6528 : finiteState 6528 2470 :=
  finiteBlockSound 128 6400 2426 0x260f005300000000016704a3002b002b00350029002f017f00000251000000000000000000470000003d03ad0000002904190083081500000035000047b101a30133000019790515128f2a970000000000000000058f002f102b015b2e1f0000136d002b0029000000530000013900b30d8d002f0000006100e3003500000445002901390fd90407000000470000000005bf06850000000000001357033d000002e7003500970107003d000000000b2d00000047002f0029002b002b000017cb000000c50e5d00a700001445059f1bf7002f0029008300000000091d02810641000001e700351e8900000000075501e71aa70000007100000000000000c7 2470 finiteTo6400 (by decide +kernel)

lemma finiteTo6656 : finiteState 6656 2514 :=
  finiteBlockSound 128 6528 2470 0x2a1000000000833017b0047002b002b0a67080500000000011900000000002900001aad01673d9700000000259f0083000000710a31003d0d850029003d002f0e710469000000e3000000df00000443010700001e8900000000002f00df00530000002b002b00351c2d000006a301a50029178d00c70407009700a7000026d5000000001607009701a5000000290000000000000e35000000470000002f00000c6d34690000028700350000044900ad003d000007db003d002b002b00000000006100290053000000000a630295000000350000007104270355000000a300290000000041cb050b00a700000000000001b70e5902dd00b30000002f0d3f0047 2514 finiteTo6528 (by decide +kernel)

lemma finiteTo6784 : finiteState 6784 2559 :=
  finiteBlockSound 128 6656 2514 0x350000041903b3136d002b002b02e30071005300000000000000fb01a302e3016f01cd002f00000029000000a70000000000614b43073700001b4f00610000002f003d00292cb3003d00970000025f0071000000470000009705a70000017b002b002b31d5000048cd00350000000048010000279d145900530029004700000000002f040f0000000000001147000000b3003539790029000000a70000002f000000000bcb00c500000000000000fb000025f900e3002b002b22e5003d00000000003d0ac100000c2f00830029000000000c07003502e70000000000000000002f004702b3000000294a39000000000c41007100610c070000018d002f0061 2559 finiteTo6656 (by decide +kernel)

lemma finiteTo6912 : finiteState 6912 2604 :=
  finiteBlockSound 128 6784 2559 0x312d03350b2d002b002b2ff9000000001c5502dd01e70000017f0097031d040900830000002f267b009700350071000000290000042d00470000016700000000010703c70000055d040900a7002900a30000003500000000000001f7002b002b000015110000002f00000053007100610347000000000233006100003aa900e300000029458f0000191500df00000000000000000035000003f5000000df0029473900b3015b028100000000000000c50000002b002b0000000007e10035000006cd0083002f003d000005c9003d0527005301330029000000000133028d091d002f146f00c701750000058f004700000029000035330000000001390000 2604 finiteTo6784 (by decide +kernel)

lemma finiteTo7040 : finiteState 7040 2652 :=
  finiteBlockSound 128 6912 2604 0x1f300ad0029002b00a3002f02330000017b09c7003500000000004700000053357d00fb00c5000000002e9d000000000000044516d92ccb4289002900b302c503f500470000000000000071002f0000000000c701670029003d002b002b003d341b07f70000048b002f04cf00001b6500000000000003c7106900000000003501b70000005300000000007100290fa300000000000042d304cf00001e4d0000000000003fd300000029002f00610000002b002b00000061000000000083000000350a9f0053002f00000f43000000000047003d015b0000003d11c300a7002900003b810119000000354d9b00e30223000004fd0000000000ad00290000 2652 finiteTo6912 (by decide +kernel)

lemma finiteTo7168 : finiteState 7168 2688 :=
  finiteBlockSound 128 7040 2652 0x470313002b002b40df0a850aa92e0700290000000000830ce3003500003341000000000305146f00470061089f000003970000002f0dfd00000053000000000000003500000029000007cd0c732263002f0175034700003c53002b002b163d00000029204d003d017b0071003d0133067f0000000001334a8f005303b3000016e500000035078d0000013933a3004700a7002f239505d500291ab90000033d00ad020b00001e71000000710035002f002b002b00290047008300e325730000078d000000b300000000000013bb00df00000000370700000fd9000001c927d1003d00000883003d0000002900610035002f0000443b0061000007cf009700a7 2688 finiteTo7040 (by decide +kernel)

lemma finiteTo7296 : finiteState 7296 2732 :=
  finiteBlockSound 128 7168 2688 0x2b002b03ad00c5000000470ad9008300000000000004b10029017f0000015b00df033d02a5085d16191867005305bf00000000002f000002dd00000000000000a71981003510af01c9000000000029000000000000002b002b000000b3000026350000024100610000002900350000003d00000000002f00000000010706532285000005fb00710623065b061f06472089002f00000287004700c501b728bb002903fd0000000000ad0000002b002b008301190fef000000002a010029009700fb00a300c7007100c709590097000000000053002f0035000000000000000000000000031d13490761003d4f6d015b002f002900000000045500000175 2732 finiteTo7168 (by decide +kernel)

lemma finiteTo7424 : finiteState 7424 2777 :=
  finiteBlockSound 128 7296 2732 0x2b002b003d0e750029003d03fd0000013300c501b7000001392ba3002f144524d7019900290107137b079d0000013900350000061f000000c7102100c7000000000000000002a50053000004eb000000ad051501e7002b002b002902b3002f000000a700000d6933c10000024101f701cd0035018d00290000002f074b003d23f90000003d00000053000000000000025f009700000000000000350000028d009700000000006106b900000029002b0061000001a31ad747870000002f02a1000026810000161500290449000000002077000000000000002f000000350000000000000047007100000000000000530000000000e30761003d0469016f0029 2777 finiteTo7296 (by decide +kernel)

lemma finiteTo7552 : finiteState 7552 2819 :=
  finiteBlockSound 128 7424 2777 0x2b002f008300000000000000b30295003d002900a7003d0000000001f3079d0000006102bd0000000005b300610029000000000035017f00a30047005300004fbb0000002f151102e301c90000000039af00df002b002b02e3314300353347002f004700290d6901750000000004250107009700001d6300000407000000c5002901190000152b0000003d02230971003d00000000056500000aed000000350000002f000000830000002b002b000000003c97483d002900000b650000002f000020b9007100350047019900fb000033b9002900001529000001a5000012b50aed0053006100000000000000ad00610047082900a736d100b312d100000000 2819 finiteTo7424 (by decide +kernel)

lemma finiteTo7680 : finiteState 7680 2865 :=
  finiteBlockSound 128 7552 2819 0x7100000000000000001ec729f315251cc908dd000019a301070449002900350000003d000000000000002f064d000001b70000100300970029000000000000007100000097002f00000d2b000000001c4b002b002b0053000002dd0000000000350dc700000000040700611b3700290a632c770427507100000d2d000000000000000007cf05d1002f0029020b099b01a300ad0dd5003d00002e37003d05f30083143b002f00a7002b002b004700c70335011900000e57000000000000086900290a8b00000000000000352f0b153d2e7f049d004706b90000000000290000000000710000002f00000f0d0000000006bb0035000000ad000004d50053002b 2865 finiteTo7552 (by decide +kernel)

lemma finiteTo7808 : finiteState 7808 2902 :=
  finiteBlockSound 128 7680 2865 0x161900470000399b0097005300000000002f33cb3a1f00970000000000c7007100c7003527af0029003d0047002f003d00000000000014bd00ad000017cb03cb00000029000000001345003500000000002b002b2d4d4a6b00a7018d0000007117f301070b57040f00e30a1f0000002f0469082700000fef0029356f00002291000000001c27048b0000002f0035000000470000002900000463008300ad006103b3003d0000002b002b013344f907eb00531391003502c5004701670139000000000000000000a704430029002f1d3900000000000000fb025102810000109d00000000031d0029002f06cd000001cd005300a300c50035000011f5002b002b 2902 finiteTo7680 (by decide +kernel)

lemma finiteTo7936 : finiteState 7936 2940 :=
  finiteBlockSound 128 7808 2902 0x4b1f2b6d000002e7064d00a7003500472b8d002f05bf00000000006100000000000012fd00610000207d01750de700000029139d003d0000017f003d0071156700b300ad00000000000000000029002b002b109d002f00003f9100000000586f0000000000530000343700c500000000002f00000047003500a701e70071017501190029015b016f000002870000000001a500000083558501990000004700290cb50000002b002b0cf101a500a3003d03f5002f003d03c70035000000003c35000000002e253373000000000000002f050b0419002900e300005597006100000035308502410061036d09a3234507eb00290a57000007270083002b002b00c5 2940 finiteTo7808 (by decide +kernel)

lemma finiteTo8064 : finiteState 8064 2977 :=
  finiteBlockSound 128 7936 2940 0x3970029089b00003bad163d24f70035000001f703b30053248503050119017f000003132a97000000a700000000000010c1013901f30035002901330000003d32f90133003d00000139002b002b0000025f01070029004700713a3106410f290061022300a3000000000bc3565d0000305900c500000000003502a1000000473d21028d00000000000000290083000000c72be70000002f007123f93b450000002b002b0000002907550233085f00000000002f0c4101c9003d19810053003d0000000000b3594b00000000000000000167000000df3d19009702a5002900fb0000003500470097024100000b6f000000830000002f002b002927770053 2977 finiteTo7936 (by decide +kernel)

lemma finiteTo8192 : finiteState 8192 3020 :=
  finiteBlockSound 128 8064 2977 0xc75c2900c70d79038f481900530029000000000000000000df07db000007cd002f0000000001c901a300df00000000017b00000fe90000000002e7002f5aa3018d0233002900000f7f002b002b01190a31003d01cd000000002a650000000000294261003500000000000000001915000000530000020b00710de50000002f0000052700ad0000008306850000103f1bc50000000000290000002f00000000002b002b028100350000028d0097000027170029000000000071009700a700000b6501b71307003d089b0047003d0035050b0b510d2b493d100f00b3002f000000c5188f092b10b10029000000830000000000474ee9002b002b000002a50000 3020 finiteTo8064 (by decide +kernel)

lemma finiteTo8320 : finiteState 8320 3062 :=
  finiteBlockSound 128 8192 3020 0x167002f00000000386500002e0100610000457d00290000006100000047002f000000350aa900ad1c190000000000000000025101b7017f01cd24170175000007550107002b002b12fd002904550000000000c5003d2ccb4639003d01a53dbb002f005300350029000000a70000000000b300002027000000000097002f00830355017b020b40a3009700ad0035018d01750071000000001c45002b0029000000000ce3016f02bd03ad0047000000000e3b000055a90000002901990000002f00000000000000000053015b3a79003500610047003d05a700a7002f0000388f02950083000000c50000000000000029002b002b0000003501070000 3062 finiteTo8192 (by decide +kernel)

lemma finiteTo8448 : finiteState 8448 3102 :=
  finiteBlockSound 128 8320 3062 0x1aab000000470029002f531d000000b30a670071000000e32bfd00530119016700a70029000001c904690035004700000000000000ad3fad044900000d0f1247065300000851002b002b002f000000000061003508052b55002900610000009700c5016f003d002f0000003d00df0000000000c7002900c703ad000000834c61005300000000000000000000000000a708cb0047003509f502a10000002b002b02dd000000000000002f002901e7000000000000007104cd01e70047003502bd00530139002f00290000364d079f3a130000000000000133013900a32921003d00830000003d0000000057d3011900000000002b002b0000000000b300290035 3102 finiteTo8320 (by decide +kernel)

lemma finiteTo8576 : finiteState 8576 3150 :=
  finiteBlockSound 128 8448 3102 0x2230000000028bd27170000081514750029000000352195015b049d000002235c4b00970425018d06cd139f00293c0d002f52c7005300000107017b159b000000a70000002b002b0000130d002f029501f3000001b70035000000000000055100fb002900000000024116e504070000003d06bb0053003d1343000002870029000004a300e3000000000fbb2cb3002f401b000000a331990061002b002b0047000000001c1300000000002f1af3000000000000002904b1000000000000000000351cb5175d2f0b0000000000c500000029007100000000000000530de5000000000000000000000035003d002f0107002b002b00fb00000000000000000000 3150 finiteTo8448 (by decide +kernel)

lemma finiteTo8704 : finiteState 8704 3186 :=
  finiteBlockSound 128 8576 3150 0x251003d00000000003d00610000007103052ed30061002f003500290b570000000000000000042700530e17000000b30000002f0199002902e702a1017f00000035002b002b1345015b00000a49007100e30000000001750000004700000000020b000000000139327b028d0029000000830000002f00ad0133474b003d000007f70035156b00000029000001990053002f02a501c90000002b002b00df000000003c0100001ddb00b3003509f500df1e0726dd00000a39000001190000002960ad0000000041930737016f006100530000002f008300610000002901f30bb75ca701a300c705fb004717f30035002b002b07d316d9003d00000000003d07db 3186 finiteTo8576 (by decide +kernel)

lemma finiteTo8832 : finiteState 8832 3223 :=
  finiteBlockSound 128 8704 3186 0x1d87003505d5000000a300000dc7003d02c50305003d0000002f2f7d00ad23590000038f0029224f03c70107007100000000000035dd0000034714b1169300470029002b003500000061000000c5051101670061000000c70000002f000000004a230397099b004736e9008300355d170000020b07d3002900000f950000000000ad005300a70000003d5e310000003d028d00290000002b002b000000002821083301cd0000543b03cb033d00000035000002a500000313002f0000000000e330850000000002dd002901b700470083335f04b1002f00350000000002330000010700000029000000530119002b002b1da700a7004700000551595d01a500fb 3223 finiteTo8704 (by decide +kernel)

lemma finiteTo8960 : finiteState 8960 3267 :=
  finiteBlockSound 128 8832 3223 0x27551d9f3445003500fb0133018d0000000001330ab500000000003d11fb26ef003d00470a1300ad13df00004771002902bd3ae10000005300001f012acd002b002b0000017b000000000029059f634f173308690000000000000000002f00000ac1015b008300000000000002e70d13003500002573000000000000277740b70029000000000061011900710000000000611795002b002b0035003d0029002f0419000000a7467b00000000640111050047000000001ab900c5002f000001a3000000001fbb00970083000005650c11000000290097065b00470035005300df00000000000000000000002b002b002900df000018df0000000007e1002f0313 3267 finiteTo8832 (by decide +kernel)

lemma finiteTo9088 : finiteState 9088 3307 :=
  finiteBlockSound 128 8960 3267 0x355002900000047000030a9006100000000000000000000000000000107122900df00000000002f07610000003d004764f100351b9d06b900293899002b002b0000002f02bd0000000000000bc3000000530577002900a71b05003507cf0083000000b300000000007101f3017503f50f7f000000fb07f71b83000016e100000000042d002f1d3f00000029000000000053002b002b00000097017b00350000002f000013eb002900711d4b05b357d103b300001da70000011940670047268f017500830035000000c7000000c700610000010703970281000005cb002901390241002f220901b7002b002b016f00000000000001390053002900000409002f 3307 finiteTo8960 (by decide +kernel)

lemma finiteTo9216 : finiteState 9216 3356 :=
  finiteBlockSound 128 9088 3307 0x10a300000053000000a7040f00291ee32921004746cf00000000000000350000044500000295017f002f0000000000000000003d07610000003d002b002b00c7006100290053000000000061000000000e3503ad00000119008308f901b70029000000000000621700ad002f0000028700000000445900b30047000000a30000000001670000002f16cf00000000122b002b002b0029164f055d000000000000004702c50000016f00000053003d00000029003d0000000005f30223008306850000000000e30071002f000000ad352d3a4b000000000000022303550000000002330000002f0029002b00530000000000351543051501f30455626500000d81 3356 finiteTo9088 (by decide +kernel)

lemma finiteTo9344 : finiteState 9344 3396 :=
  finiteBlockSound 128 9216 3356 0x7115d7130d00002e850000002f00b30000000000290000058f01e703ad0035539f000000000000000000000ab54c0100001e0700a3002b002b0097003d00000a67003d05cb003500970029017b002f008300000b2d000000000047005360e900df06b91aad00290000002f0000031d00ad00df023301a306bb0000006121d7013900470119006100350727002b002b064d000021a1000000a700000029000000000071655705d100000133002f03fd003500000083003d00290000003d07370000010700000000002f4f25000000000a315975025f202d521b033508830db70000002b002b000000470000000000290000003500000000000000b3137b 3396 finiteTo9216 (by decide +kernel)

lemma finiteTo9472 : finiteState 9472 3430 :=
  finiteBlockSound 128 9344 3396 0x4fd0985002903050000003502dd0097000000530000000000ad00c5009700000029000001190000019902b30000000004cf00000527002b002b0000127d000000470ac1018d08330000003d00350000003d002f0ceb002917b33703000004cf0000000000000000004702e700e3085d18fd00290035028d01b73c1f00000d0f0ffb017500000000000014e7002b002b307d1b05002f00b3000001670e71000002810000017b04550029000000c700c5002f000004430035005300a70061000000000071002900610347003d413300470bfb00000000017526653517015b00350000002b002b0dff206551350000089f079d002f0d010047005300290d8100e3 3430 finiteTo9344 (by decide +kernel)

lemma finiteTo9600 : finiteState 9600 3470 :=
  finiteBlockSound 128 9472 3430 0x107000058d50053030500000000002901392737000028d500000959002f00c7065b00c700470000017f0029000035dd00b30000002b002b002f000021fb00710dfd0061474d008358c101f7004700000e8700000119003d00001b4f003d0241002900000000000001a500000053064d01c90000166d00000035002f00295077000001a501f301cd00fb002b002b0000029500000000002f267b00000a810d850035000000df04490a1f00830053047f0d01002900ad00df4d810000000042f1042d0000244332e9016f000000000029003d00000000003d002f004700000000002b002b079d0463000000000000000000a30251002f0000178d006100000000 3470 finiteTo9472 (by decide +kernel)

lemma finiteTo9728 : finiteState 9728 3514 :=
  finiteBlockSound 128 9600 3470 0x100f002f038f02e30047000033730bcb000003cb02a10000002900000071002f00532f7513df00fb00000000000000000047002b002900000000003504a300000083000000b30000000000000407000013eb501d04b10000017b00ad00710ffb002f003502415117003d0029000001cd0000000002230061047f0233002f000000610000143b0029002b002b05a7000000c502232047004700000000041902e700000000003500e3072700a32b6f0000058f0000000002bd000000000029002f00001aff000000530000000000352e7920470000028100000029002f003d002b002b003d000007cf00002dc500000097000000000000015b057701396c5f0071 3514 finiteTo9600 (by decide +kernel)

lemma finiteTo9856 : finiteState 9856 3551 :=
  finiteBlockSound 128 9728 3514 0xad0000002f00c51c2b01b714b7000001a3000000475e75025f00000f95000000000029003500000000018d02dd1115002b002b19a30000000000712309002944fb017f3745002f00001f9704eb01e70f310cf10000000018130000000000000287002f00a3003500000c2f0000003d01c900e3002900000000004700000000068500000000002b002b000000000035002900fb00c70000017500c55507008300000047002f000001070b990b2d017b00a700970061033d130700533e1d0061002f00000c070029000000b30167000000351b830dff0000018d0000002b002b049d00295d0b00df003d00000175003d00000119000002e300352c8110fd1da5 3551 finiteTo9728 (by decide +kernel)

lemma finiteTo9984 : finiteState 9984 3597 :=
  finiteBlockSound 128 9856 3551 0x3d00c71025003d000000ad0463000000c50829040926d500000000000000a30000000031ff00000035017f0029002b002b00000083028d01a50061115f0000015b000000000000002903b300006295003500000000035500712a650000004746b100a700b30000000000000000005304b1000012df12c10000003d00000029003d0000002b002b0139002f000000000000003500000000007100290000013904eb22db0000002f0000103f097105272dc72519000000000000003502510000000000000000000001f700003fe903c70029085f005300000133002b002b00b300e3000000000167002f016f00290c736e150061003d01990000003d00354d33 3597 finiteTo9856 (by decide +kernel)

lemma finiteTo10001 : finiteState 10001 3602 :=
  finiteBlockSound 17 9984 3597 0x1c906a300000000003523dd002f01cd0000206518eb0f43002900470000000002a5 3602 finiteTo9984 (by decide +kernel)

lemma finite_10000 (n : ℕ) (hl : 886 ≤ n) (hu : n ≤ 10000) :
    2 * primeCount n < n + 1 :=
  finiteTo10001.2 n hl (by omega)

lemma seed_upper : primeCount 10000 ≤ 3650 := by
  have h : finiteCount 10001 ≤ 3602 := finiteTo10001.1
  change finiteCount 10001 ≤ 3650
  omega

end A210527Sieve

namespace A210527Band

open OMA.S_oeis_a210527
open A210527Masks A210527Bits

/-- Counts primes in a prefix of exactly S terms. -/
def prefixCount (S : ℕ) : ℕ :=
  ((Finset.range S).filter (fun k => (a k).Prime)).card

/-- The count at the endpoint is bounded and every required earlier prefix is valid. -/
def State (S U : ℕ) : Prop :=
  prefixCount S ≤ U ∧ ∀ n : ℕ, 886 ≤ n → n < S → 2 * primeCount n < n + 1

lemma splitCount (S B : ℕ) :
    prefixCount (S+B) = prefixCount S +
      ((Finset.range B).filter (fun i => (a (S+i)).Prime)).card := by
  classical
  unfold prefixCount
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]

lemma prefix_le (S B : ℕ) : prefixCount (S+B) ≤ prefixCount S + B := by
  rw [splitCount]
  exact Nat.add_le_add_left ((Finset.card_filter_le ..).trans_eq (Finset.card_range B)) _

lemma block_count (S B : ℕ) (cs : List (ℕ × ℕ)) (hS : 100 ≤ S)
    (hc : ∀ c ∈ cs, 0 < c.1 ∧ c.2 < c.1)
    (hd : ∀ c ∈ cs, ∀ k ≥ 100, k % c.1 = c.2 → ¬ (a k).Prime) :
    prefixCount (S+B) ≤ prefixCount S +
      (B - popFast B (maskFrom B S (prepare B cs))) := by
  let certified := (Finset.range B).filter (fun i =>
    (maskFrom B S (prepare B cs)).testBit i)
  let primes := (Finset.range B).filter (fun i => (a (S+i)).Prime)
  have disj : Disjoint certified primes := by
    refine Finset.disjoint_left.mpr (fun i hi hp => ?_)
    obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hi
    obtain ⟨c, hcs, eq⟩ := mask_sound B S cs hc i (Finset.mem_range.mp hi) hit
    exact hd c hcs (S+i) (by omega) eq (Finset.mem_filter.mp hp).2
  have sub : certified ∪ primes ⊆ Finset.range B :=
    Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have card := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj, Finset.card_range] at card
  have hcard : certified.card = popFast B (maskFrom B S (prepare B cs)) :=
    (popFast_eq ..).symm
  rw [splitCount]
  change _ ≤ prefixCount S + (B - _)
  change prefixCount S + primes.card ≤ _
  omega

lemma step {S U B : ℕ} (cs : List (ℕ × ℕ)) (hS : 100 ≤ S)
    (hc : ∀ c ∈ cs, 0 < c.1 ∧ c.2 < c.1)
    (hd : ∀ c ∈ cs, ∀ k ≥ 100, k % c.1 = c.2 → ¬ (a k).Prime)
    (st : State S U) (margin : 2*U+B < S) :
    State (S+B) (U + (B - popFast B (maskFrom B S (prepare B cs)))) := by
  constructor
  · exact (block_count S B cs hS hc hd).trans (Nat.add_le_add_right st.1 _)
  · intro n hlow hn
    by_cases hlt : n < S
    · exact st.2 n hlow hlt
    · have h := prefix_le S (n+1-S)
      rw [show S+(n+1-S) = n+1 by omega] at h
      have hp := st.1
      change 2 * prefixCount (n+1) < n+1
      omega

/-- Check consecutive blocks of equal width with previously prepared residue masks. -/
def runBlocks (B : ℕ) (rows : List ((ℕ × ℕ) × ℕ)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, U => some U
  | k+1, S, U =>
    if 2*U + B < S then
      runBlocks B rows k (S+B) (U + (B - popFast B (maskFrom B S rows)))
    else none

lemma runBlocks_sound (B : ℕ) (cs : List (ℕ × ℕ))
    (hc : ∀ c ∈ cs, 0 < c.1 ∧ c.2 < c.1)
    (hd : ∀ c ∈ cs, ∀ k ≥ 100, k % c.1 = c.2 → ¬ (a k).Prime)
    (k S U V : ℕ) (hS : 100 ≤ S) (st : State S U)
    (ev : runBlocks B (prepare B cs) k S U = some V) :
    State (S + k*B) V := by
  induction k generalizing S U with
  | zero =>
    simp [runBlocks] at ev
    simpa [← ev] using st
  | succ k ih =>
    simp only [runBlocks] at ev
    split at ev
    next hm =>
      have st' := step cs hS hc hd st hm
      have h := ih (S+B) _ (by omega) st' ev
      rwa [Nat.succ_mul, show S + (k*B+B) = S+B+k*B by omega]
    next => contradiction

end A210527Band

namespace A210527Band

open OMA.S_oeis_a210527
open A210527Sieve A210527Masks

def bandClasses : List (ℕ × ℕ) := (allClasses seedGroups).take 800

lemma band_mods (c : ℕ × ℕ) (hc : c ∈ bandClasses) : 0 < c.1 ∧ c.2 < c.1 := by
  apply seed_mods c
  exact List.mem_of_mem_take hc

lemma band_nonprime (c : ℕ × ℕ) (hc : c ∈ bandClasses) (k : ℕ) (hk : 100 ≤ k)
    (hit : k % c.1 = c.2) : ¬ (a k).Prime := by
  apply seed_nonprime c _ k hk hit
  exact List.mem_of_mem_take hc

lemma band_start : State 10001 3650 := by
  refine ⟨A210527Sieve.seed_upper, fun n hn hlt => ?_⟩
  exact A210527Sieve.finite_10000 n hn (by omega)

def band_0 :=
  runBlocks_sound 2048 bandClasses band_mods band_nonprime 4 10001 3650 7146
    (by decide) band_start (by decide +kernel)

def band_1 :=
  runBlocks_sound 2048 bandClasses band_mods band_nonprime 1 18193 7146 8019
    (by decide) band_0 (by decide +kernel)

def band_2 :=
  runBlocks_sound 4096 bandClasses band_mods band_nonprime 4 20241 8019 15080
    (by decide) band_1 (by decide +kernel)

def band_3 :=
  runBlocks_sound 4096 bandClasses band_mods band_nonprime 4 36625 15080 22130
    (by decide) band_2 (by decide +kernel)

def band_4 :=
  runBlocks_sound 8192 bandClasses band_mods band_nonprime 4 53009 22130 36314
    (by decide) band_3 (by decide +kernel)

def band_5 :=
  runBlocks_sound 8192 bandClasses band_mods band_nonprime 3 85777 36314 46933
    (by decide) band_4 (by decide +kernel)

def band_6 :=
  runBlocks_sound 16384 bandClasses band_mods band_nonprime 4 110353 46933 75273
    (by decide) band_5 (by decide +kernel)

def band_7 :=
  runBlocks_sound 16384 bandClasses band_mods band_nonprime 4 175889 75273 103391
    (by decide) band_6 (by decide +kernel)

def band_8 :=
  runBlocks_sound 32768 bandClasses band_mods band_nonprime 4 241425 103391 159450
    (by decide) band_7 (by decide +kernel)

def band_9 :=
  runBlocks_sound 32768 bandClasses band_mods band_nonprime 3 372497 159450 201642
    (by decide) band_8 (by decide +kernel)

def band_10 :=
  runBlocks_sound 65536 bandClasses band_mods band_nonprime 4 470801 201642 313962
    (by decide) band_9 (by decide +kernel)

def band_11 :=
  runBlocks_sound 65536 bandClasses band_mods band_nonprime 3 732945 313962 398111
    (by decide) band_10 (by decide +kernel)

def band_12 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 929553 398111 622472
    (by decide) band_11 (by decide +kernel)

def band_13 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 1453841 622472 846862
    (by decide) band_12 (by decide +kernel)

def band_14 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 1978129 846862 1071035
    (by decide) band_13 (by decide +kernel)

def band_15 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 2502417 1071035 1295289
    (by decide) band_14 (by decide +kernel)

def band_16 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 3026705 1295289 1519537
    (by decide) band_15 (by decide +kernel)

def band_17 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 3550993 1519537 1744080
    (by decide) band_16 (by decide +kernel)

def band_18 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 4075281 1744080 1968407
    (by decide) band_17 (by decide +kernel)

def band_19 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 4599569 1968407 2192852
    (by decide) band_18 (by decide +kernel)

def band_20 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 5123857 2192852 2417506
    (by decide) band_19 (by decide +kernel)

def band_21 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 5648145 2417506 2642072
    (by decide) band_20 (by decide +kernel)

def band_22 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 6172433 2642072 2866409
    (by decide) band_21 (by decide +kernel)

def band_23 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 6696721 2866409 3090930
    (by decide) band_22 (by decide +kernel)

def band_24 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 7221009 3090930 3315541
    (by decide) band_23 (by decide +kernel)

def band_25 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 7745297 3315541 3539987
    (by decide) band_24 (by decide +kernel)

def band_26 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 8269585 3539987 3764493
    (by decide) band_25 (by decide +kernel)

def band_27 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 8793873 3764493 3989173
    (by decide) band_26 (by decide +kernel)

def band_28 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 9318161 3989173 4213815
    (by decide) band_27 (by decide +kernel)

def band_29 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 9842449 4213815 4438075
    (by decide) band_28 (by decide +kernel)

def band_30 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 10366737 4438075 4662624
    (by decide) band_29 (by decide +kernel)

def band_31 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 10891025 4662624 4887261
    (by decide) band_30 (by decide +kernel)

def band_32 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 11415313 4887261 5111710
    (by decide) band_31 (by decide +kernel)

def band_33 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 11939601 5111710 5336393
    (by decide) band_32 (by decide +kernel)

def band_34 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 12463889 5336393 5561012
    (by decide) band_33 (by decide +kernel)

def band_35 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 12988177 5561012 5785540
    (by decide) band_34 (by decide +kernel)

def band_36 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 13512465 5785540 6010191
    (by decide) band_35 (by decide +kernel)

def band_37 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 14036753 6010191 6234786
    (by decide) band_36 (by decide +kernel)

def band_38 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 14561041 6234786 6459537
    (by decide) band_37 (by decide +kernel)

def band_39 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 15085329 6459537 6684153
    (by decide) band_38 (by decide +kernel)

def band_40 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 15609617 6684153 6908738
    (by decide) band_39 (by decide +kernel)

def band_41 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 16133905 6908738 7133191
    (by decide) band_40 (by decide +kernel)

def band_42 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 4 16658193 7133191 7357577
    (by decide) band_41 (by decide +kernel)

def band_43 :=
  runBlocks_sound 131072 bandClasses band_mods band_nonprime 2 17182481 7357577 7469918
    (by decide) band_42 (by decide +kernel)

lemma band_anchor : State 17444625 7469918 := band_43

end A210527Band

namespace A210527Sieve

open OMA.S_oeis_a210527
open A210527Masks (offset offset_correct)

def rotate (s : ℕ) (g : RootPair) : RootPair :=
  ⟨g.modulus, offset s g.modulus g.first, offset s g.modulus g.second⟩

lemma rotate_valid (s : ℕ) (g : RootPair) (h : g.Valid 0) :
    (rotate s g).Valid s := by
  obtain ⟨hp, hs, hr, ht, hne, h1, h2⟩ := h
  change a (0 + g.first) % g.modulus = 0 at h1
  simp only [Nat.zero_add] at h1 h2
  have root (r : ℕ) (hb : r < g.modulus) (hz : a r % g.modulus = 0) :
      a (s + offset s g.modulus r) % g.modulus = 0 := by
    have hmod : s + offset s g.modulus r ≡ r [MOD g.modulus] := by
      change _ = r % g.modulus
      rw [Nat.mod_eq_of_lt hb]
      exact offset_correct s _ r hp.pos hb
    have he : a (s + offset s g.modulus r) ≡ a r [MOD g.modulus] :=
      (((Nat.ModEq.refl 9).mul (hmod.pow 2)).add ((Nat.ModEq.refl 39).mul hmod)).add
        (Nat.ModEq.refl 83)
    exact (show _ % g.modulus = _ % g.modulus from he).trans hz
  refine ⟨hp, hs, Nat.mod_lt _ hp.pos, Nat.mod_lt _ hp.pos, ?_,
    root _ hr h1, root _ ht h2⟩
  change offset s g.modulus g.first ≠ offset s g.modulus g.second
  intro bad
  have hf := offset_correct s _ _ hp.pos hr
  rw [bad, offset_correct s _ _ hp.pos ht] at hf
  exact hne hf.symm

lemma rotate_ordered (s : ℕ) (gs : List RootPair) (lo : ℕ)
    (h : orderedRoots 0 lo gs = true) :
    orderedRoots s lo (gs.map (rotate s)) = true := by
  induction gs generalizing lo with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨hg, hv⟩, ht⟩ : (lo < g.modulus ∧ g.Valid 0) ∧ orderedRoots 0 g.modulus gs = true := by
      simpa only [orderedRoots, Bool.and_eq_true, decide_eq_true_eq] using h
    simp only [List.map_cons, orderedRoots, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hg, rotate_valid s g hv⟩, ih _ ht⟩

lemma rotate_estimate (s : ℕ) (gs : List RootPair) :
    estimate (gs.map (rotate s)) = estimate gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, estimate, ih, rotate]

/-- The finite surplus absorbs the constant error of the uniform sieve on every later interval. -/
lemma from_anchor (n : ℕ) (hn : 886 ≤ n) (s : ℕ) (u : ℕ) (hs : 100 ≤ s)
    (st : A210527Band.State s u)
    (hm : 2*u + 2*1250000 < s) : 2 * primeCount n < n + 1 := by
  by_cases hearly : n < s
  · exact st.2 n hn hearly
  have hstart : s - 1 + 1 = s := by omega
  have hu := st.1
  change A210527Band.prefixCount s ≤ u at hu
  have hprefix : primeCount (s - 1) ≤ u := by
    simpa only [primeCount, A210527Band.prefixCount, hstart] using hu
  have hvalid := rotate_ordered s seedGroups 0 seed_valid
  have hstats := rotate_estimate s seedGroups
  have slope : scale ^ 2 + 2 * (estimate (seedGroups.map (rotate s))).pairWeight ≤
      2 * scale * (estimate (seedGroups.map (rotate s))).lower := by
    rw [hstats]
    exact seed_estimates.1
  have bound := uniform_bound (n + 1 - s) hs hvalid slope
  rw [hstats] at bound
  have hsum := count_split (s-1) (n+1-s)
  rw [hstart, show s-1 + (n+1-s) = n by omega] at hsum
  have hc := seed_estimates.2
  omega

end A210527Sieve

theorem OMA.solution : type_of% @OMA.S_oeis_a210527.main := by
  intro n hn
  exact A210527Sieve.from_anchor n hn 17444625 7469918 (by decide)
    A210527Band.band_anchor (by decide)
