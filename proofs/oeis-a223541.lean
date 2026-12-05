import OMAStatements.S_oeis_a223541

/-!
Proof of OEIS A223541 (`OMA.S_oeis_a223541.main`), Piesk's conjecture on antidiagonals of the
nim-product table `T(m, n) = nimMul (2^m) (2^n)`:
1. Proves Conway's nimber algebra laws (`0`, `1`, commutativity, XOR distributivity, associativity)
   directly from the recursive `mex` definition.
2. Proves Conway's Fermat 2-power theorem by induction on `k` for `F k = 2 ^ (2 ^ k)`:
   closure under `nimMul`, shift multiplication `F k * x`, and `nimMul (F k) (F k) = F k ^^^ H k`.
3. Derives Blanco Gomez's decomposition `T m n = V (m ^^^ n) (m &&& n)` where
   `V X D = nimMul (2 ^ X) (nimMul (2 ^ D) (2 ^ D))` is injective on disjoint pairs `X &&& D = 0`.
4. Counts each fiber `{m' <= N | T m' (N - m') = T m n}` as `2 ^ bitCount (m ^^^ n)` and counts
   disjoint hyperbinary decompositions `X + 2 * D = N` (`X &&& D = 0`) as `fusc (N + 1)`.
-/

namespace OMA.P_oeis_a223541

open OMA.S_oeis_a223541

/-! ### Part 1: Basic properties of `mex` and bitwise XOR/AND helpers -/

private lemma exists_notMem_finset (s : Finset ℕ) : ∃ n : ℕ, n ∉ s := by
  refine ⟨s.sup id + 1, fun h => ?_⟩
  have hle : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
  omega

private lemma mex_notMem (s : Finset ℕ) : mex s ∉ s :=
  Nat.sInf_mem (exists_notMem_finset s)

private lemma mem_of_lt_mex {s : Finset ℕ} {k : ℕ} (hk : k < mex s) : k ∈ s := by
  by_contra h
  exact absurd (Nat.sInf_le h) (not_le_of_gt hk)

private lemma mex_le_of_notMem {s : Finset ℕ} {k : ℕ} (hk : k ∉ s) : mex s ≤ k :=
  Nat.sInf_le hk

private lemma xor_div_two (x y : ℕ) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor]

private lemma and_div_two (x y : ℕ) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_and]

private lemma xor_mod_two (x y : ℕ) :
    (x ^^^ y) % 2 = if x % 2 = y % 2 then 0 else 1 := by
  have htb : (x ^^^ y).testBit 0 = (x.testBit 0 ^^ y.testBit 0) := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at htb
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with hxy | hxy <;>
    simp_all

private lemma and_mod_two (x y : ℕ) :
    (x &&& y) % 2 = if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
  have htb : (x &&& y).testBit 0 = (x.testBit 0 && y.testBit 0) := Nat.testBit_and x y 0
  simp only [Nat.testBit_zero] at htb
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one (x &&& y) with hxy | hxy <;>
    simp_all

private lemma xor_cancel_right_iff (a b c : ℕ) : a ^^^ c = b ^^^ c ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ c) h
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
  · intro h; rw [h]

private lemma xor_cancel_left_iff (a b c : ℕ) : c ^^^ a = c ^^^ b ↔ a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b]
  exact xor_cancel_right_iff a b c

private lemma xor_eq_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  rw [← Nat.xor_self b]
  exact xor_cancel_right_iff a b b

private lemma xor_lt_or {w y z : ℕ} (h : w < y ^^^ z) : w ^^^ z < y ∨ w ^^^ y < z := by
  induction hw : w + y + z using Nat.strong_induction_on generalizing w y z with
  | h s ih =>
    subst hw
    by_cases hw0 : w = 0
    · subst hw0
      simp only [Nat.zero_xor]
      have hne : y ≠ z := by
        intro heq; subst heq; simp at h
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inr hlt
      · exact Or.inl hlt
    · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
      have hdiv_le : w / 2 ≤ (y ^^^ z) / 2 := Nat.div_le_div_right h.le
      rw [xor_div_two] at hdiv_le
      rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
      · have hsum : w / 2 + y / 2 + z / 2 < w + y + z := by omega
        rcases ih _ hsum hdiv_lt rfl with hy' | hz'
        · left
          rw [← Nat.div_add_mod (w ^^^ z) 2, ← Nat.div_add_mod y 2, xor_div_two]
          omega
        · right
          rw [← Nat.div_add_mod (w ^^^ y) 2, ← Nat.div_add_mod z 2, xor_div_two]
          omega
      · have hmod_lt : w % 2 < (y ^^^ z) % 2 := by
          have hw_eq := (Nat.div_add_mod w 2).symm
          have hyz_eq := (Nat.div_add_mod (y ^^^ z) 2).symm
          rw [xor_div_two] at hyz_eq
          omega
        have hw_mod : w % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one w with h0 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one (y ^^^ z) with h0' | h1' <;> omega
        have hyz_mod : (y ^^^ z) % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (y ^^^ z) with h0' | h1' <;> omega
        rw [xor_mod_two] at hyz_mod
        rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;>
          rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
        · simp [hy0, hz0] at hyz_mod
        · right
          have hm : (w ^^^ y) % 2 = 0 := by rw [xor_mod_two, hw_mod, hy0]; simp
          rw [← Nat.div_add_mod (w ^^^ y) 2, ← Nat.div_add_mod z 2, xor_div_two, hm, hz1]
          have : w / 2 ^^^ y / 2 = z / 2 := by
            rw [hdiv_eq, Nat.xor_assoc, Nat.xor_comm (z / 2) (y / 2), ← Nat.xor_assoc,
              Nat.xor_self, Nat.zero_xor]
          omega
        · left
          have hm : (w ^^^ z) % 2 = 0 := by rw [xor_mod_two, hw_mod, hz0]; simp
          rw [← Nat.div_add_mod (w ^^^ z) 2, ← Nat.div_add_mod y 2, xor_div_two, hm, hy1]
          have : w / 2 ^^^ z / 2 = y / 2 := by
            rw [hdiv_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          omega
        · simp [hy1, hz1] at hyz_mod

private lemma xor_lt_two_pow (k : ℕ) : ∀ x y : ℕ, x < 2 ^ k → y < 2 ^ k → x ^^^ y < 2 ^ k := by
  induction k with
  | zero =>
    intro x y hx hy
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x y; simp
  | succ k ih =>
    intro x y hx hy
    have hxp : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
    have hyp : y / 2 < 2 ^ k := by rw [pow_succ'] at hy; omega
    have hdiv := ih (x / 2) (y / 2) hxp hyp
    rw [← Nat.div_add_mod (x ^^^ y) 2, xor_div_two]
    have hmod : (x ^^^ y) % 2 ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with h0 | h1 <;> omega
    rw [pow_succ']
    omega

private lemma eq_of_div_mod_two {a b : ℕ} (hd : a / 2 = b / 2) (hm : a % 2 = b % 2) : a = b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hd, hm]

private lemma pow_two_mul_add_xor (k : ℕ) :
    ∀ q r : ℕ, r < 2 ^ k → (2 ^ k * q) ^^^ r = 2 ^ k * q + r := by
  induction k with
  | zero =>
    intro q r hr
    have : r = 0 := by omega
    subst r; simp
  | succ k ih =>
    intro q r hr
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hrp : r / 2 < 2 ^ k := by rw [hpow] at hr; omega
    have ihq := ih q (r / 2) hrp
    apply eq_of_div_mod_two
    · rw [xor_div_two, hpow, mul_assoc, Nat.mul_div_right _ (by omega), Nat.mul_add_div (by omega)]
      exact ihq
    · have h1 : (2 ^ (k + 1) * q) % 2 = 0 := by rw [hpow, mul_assoc, Nat.mul_mod_right]
      rw [xor_mod_two, h1, hpow, mul_assoc, Nat.mul_add_mod]
      rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
      · simp [hr0]
      · simp [hr1]

private lemma add_eq_xor_add_two_and (m n : ℕ) :
    m + n = (m ^^^ n) + 2 * (m &&& n) := by
  induction hs : m + n using Nat.strong_induction_on generalizing m n with
  | h s ih =>
    subst hs
    by_cases h0 : m = 0 ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hsub : m / 2 + n / 2 < m + n := by omega
      have hih := ih _ hsub (m / 2) (n / 2) rfl
      rw [← xor_div_two, ← and_div_two] at hih
      have hxm : (m ^^^ n) = 2 * ((m ^^^ n) / 2) + (m ^^^ n) % 2 :=
        (Nat.div_add_mod (m ^^^ n) 2).symm
      have ham : (m &&& n) = 2 * ((m &&& n) / 2) + (m &&& n) % 2 :=
        (Nat.div_add_mod (m &&& n) 2).symm
      have hm : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      conv_lhs => rw [hm, hn]
      rw [hxm, ham]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1 <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
      · have hx' : (m ^^^ n) % 2 = 0 := by rw [xor_mod_two, hm0, hn0]; rfl
        have ha' : (m &&& n) % 2 = 0 := by rw [and_mod_two, hm0, hn0]; rfl
        rw [hm0, hn0, hx', ha']; linarith
      · have hx' : (m ^^^ n) % 2 = 1 := by rw [xor_mod_two, hm0, hn1]; rfl
        have ha' : (m &&& n) % 2 = 0 := by rw [and_mod_two, hm0, hn1]; rfl
        rw [hm0, hn1, hx', ha']; linarith
      · have hx' : (m ^^^ n) % 2 = 1 := by rw [xor_mod_two, hm1, hn0]; rfl
        have ha' : (m &&& n) % 2 = 0 := by rw [and_mod_two, hm1, hn0]; rfl
        rw [hm1, hn0, hx', ha']; linarith
      · have hx' : (m ^^^ n) % 2 = 0 := by rw [xor_mod_two, hm1, hn1]; rfl
        have ha' : (m &&& n) % 2 = 1 := by rw [and_mod_two, hm1, hn1]; rfl
        rw [hm1, hn1, hx', ha']; linarith

private lemma and_xor_right (a b c : ℕ) : a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and, Nat.testBit_xor, Bool.and_xor_distrib_left]

private lemma and_lt_of_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) : a &&& b < 2 ^ k := by
  induction k generalizing a b with
  | zero =>
    have : a = 0 := by omega
    subst a; simp
  | succ k ih =>
    have hap : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    have hdiv := ih (b := b / 2) hap
    rw [← Nat.div_add_mod (a &&& b) 2, and_div_two, pow_succ']
    have : (a &&& b) % 2 ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one (a &&& b) with h0 | h1 <;> omega
    omega

/-! ### Part 2: Conway's `nimMul` algebraic laws from `mex` -/

private noncomputable def excl (a b : ℕ) : Finset ℕ :=
  ((Finset.range a) ×ˢ (Finset.range b)).attach.image fun ⟨p, _⟩ =>
    nimMul p.1 b ^^^ nimMul a p.2 ^^^ nimMul p.1 p.2

private lemma nimMul_eq_mex (a b : ℕ) : nimMul a b = mex (excl a b) := by
  conv_lhs => unfold nimMul
  rfl

private lemma mem_excl_iff (a b z : ℕ) :
    z ∈ excl a b ↔ ∃ a' < a, ∃ b' < b, z = nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' := by
  simp only [excl, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a', b', ⟨ha, hb⟩, rfl⟩
    exact ⟨a', ha, b', hb, rfl⟩
  · rintro ⟨a', ha, b', hb, rfl⟩
    exact ⟨a', b', ⟨ha, hb⟩, rfl⟩

private lemma nimMul_ne_excl {a b a' b' : ℕ} (ha : a' < a) (hb : b' < b) :
    nimMul a b ≠ nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' := by
  rw [nimMul_eq_mex]
  intro h
  have hmem : nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' ∈ excl a b :=
    (mem_excl_iff a b _).mpr ⟨a', ha, b', hb, rfl⟩
  rw [← h] at hmem
  exact mex_notMem (excl a b) hmem

private lemma exists_excl_of_lt {a b u : ℕ} (hu : u < nimMul a b) :
    ∃ a' < a, ∃ b' < b, u = nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' := by
  rw [nimMul_eq_mex] at hu
  exact (mem_excl_iff a b u).mp (mem_of_lt_mex hu)

private lemma nimMul_le_of_not_excl {a b z : ℕ}
    (hz : ∀ a' < a, ∀ b' < b, z ≠ nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b') :
    nimMul a b ≤ z := by
  rw [nimMul_eq_mex]
  apply mex_le_of_notMem
  rw [mem_excl_iff]
  rintro ⟨a', ha, b', hb, heq⟩
  exact hz a' ha b' hb heq

private lemma nimMul_zero_left (b : ℕ) : nimMul 0 b = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  exact nimMul_le_of_not_excl fun a' ha => by omega

private lemma nimMul_zero_right (a : ℕ) : nimMul a 0 = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  exact nimMul_le_of_not_excl fun _ _ b' hb => by omega

private lemma nimMul_comm (a b : ℕ) : nimMul a b = nimMul b a := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    subst hs
    apply le_antisymm
    · refine nimMul_le_of_not_excl fun a' ha b' hb => ?_
      rw [ih _ (by omega) a' b rfl, ih _ (by omega) a b' rfl, ih _ (by omega) a' b' rfl]
      rw [Nat.xor_comm (nimMul b a') (nimMul b' a)]
      exact nimMul_ne_excl hb ha
    · refine nimMul_le_of_not_excl fun b' hb a' ha => ?_
      rw [ih _ (by omega) b' a rfl, ih _ (by omega) b a' rfl, ih _ (by omega) b' a' rfl]
      rw [Nat.xor_comm (nimMul a b') (nimMul a' b)]
      exact nimMul_ne_excl ha hb

private lemma nimMul_one_left (b : ℕ) : nimMul 1 b = b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    apply le_antisymm
    · refine nimMul_le_of_not_excl fun a' ha b' hb => ?_
      have : a' = 0 := by omega
      subst this
      rw [nimMul_zero_left, nimMul_zero_left, Nat.zero_xor, Nat.xor_zero, ih b' hb]
      omega
    · by_contra hlt
      have hlt' : nimMul 1 b < b := not_le.mp hlt
      have hmem : nimMul 1 b ∈ excl 1 b := by
        rw [mem_excl_iff]
        refine ⟨0, by omega, nimMul 1 b, hlt', ?_⟩
        rw [nimMul_zero_left, nimMul_zero_left, Nat.zero_xor, Nat.xor_zero, ih _ hlt']
      rw [nimMul_eq_mex] at hmem
      exact mex_notMem (excl 1 b) hmem

private lemma nimMul_one_right (a : ℕ) : nimMul a 1 = a := by
  rw [nimMul_comm, nimMul_one_left]

private lemma nimMul_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < nimMul a b := by
  by_contra h0
  have heq : nimMul a b = 0 := by omega
  have hne := nimMul_ne_excl ha hb
  rw [nimMul_zero_left, nimMul_zero_right, nimMul_zero_left, Nat.zero_xor, Nat.xor_zero] at hne
  exact hne heq

private lemma nimMul_xor_right (x y z : ℕ) :
    nimMul x (y ^^^ z) = nimMul x y ^^^ nimMul x z := by
  induction hs : x + y + z using Nat.strong_induction_on generalizing x y z with
  | h s ih =>
    subst hs
    apply le_antisymm
    · refine nimMul_le_of_not_excl fun x' hx w hw heq => ?_
      rcases xor_lt_or hw with hy' | hz'
      · have ih1 := ih (x' + y + z) (by omega) x' y z rfl
        have ih2 := ih (x + (w ^^^ z) + z) (by omega) x (w ^^^ z) z rfl
        have ih3 := ih (x' + (w ^^^ z) + z) (by omega) x' (w ^^^ z) z rfl
        have hw_eq : w = (w ^^^ z) ^^^ z := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hw_eq] at heq
        rw [ih1, ih2, ih3] at heq
        have hbad : (nimMul x' y ^^^ nimMul x (w ^^^ z)) ^^^ nimMul x' (w ^^^ z) = nimMul x y := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun t => t.testBit i) heq
          simp only [Nat.testBit_xor] at hi ⊢
          revert hi
          suffices ∀ x1 x2 x3 x4 x5 x6 : Bool,
              (x1 ^^ x2) = (((x3 ^^ x4) ^^ (x5 ^^ x2)) ^^ (x6 ^^ x4)) →
              ((x3 ^^ x5) ^^ x6) = x1 by
            exact this _ _ _ _ _ _
          decide
        exact nimMul_ne_excl hx hy' hbad.symm
      · have ih1 := ih (x' + y + z) (by omega) x' y z rfl
        have ih2 := ih (x + y + (w ^^^ y)) (by omega) x y (w ^^^ y) rfl
        have ih3 := ih (x' + y + (w ^^^ y)) (by omega) x' y (w ^^^ y) rfl
        have hw_eq : w = y ^^^ (w ^^^ y) := by
          rw [Nat.xor_comm y _, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hw_eq] at heq
        rw [ih1, ih2, ih3] at heq
        have hbad : (nimMul x' z ^^^ nimMul x (w ^^^ y) ^^^ nimMul x' (w ^^^ y)) = nimMul x z := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun t => t.testBit i) heq
          simp only [Nat.testBit_xor] at hi ⊢
          revert hi
          suffices ∀ x1 x2 x3 x4 x5 x6 : Bool,
              (x1 ^^ x2) = (((x3 ^^ x4) ^^ (x1 ^^ x5)) ^^ (x3 ^^ x6)) →
              ((x4 ^^ x5) ^^ x6) = x2 by
            exact this _ _ _ _ _ _
          decide
        exact nimMul_ne_excl hx hz' hbad.symm
    · by_contra hlt
      have hlt' : nimMul x (y ^^^ z) < nimMul x y ^^^ nimMul x z := not_le.mp hlt
      rcases xor_lt_or hlt' with hu | hu
      · obtain ⟨x', hx', y', hy', heq⟩ := exists_excl_of_lt hu
        have hne : y' ^^^ z ≠ y ^^^ z := fun h => by
          rw [xor_cancel_right_iff] at h; omega
        have ih1 := ih (x' + y + z) (by omega) x' y z rfl
        have ih2 := ih (x + y' + z) (by omega) x y' z rfl
        have ih3 := ih (x' + y' + z) (by omega) x' y' z rfl
        rcases lt_or_gt_of_ne hne with hlt_yz | hgt_yz
        · refine nimMul_ne_excl hx' hlt_yz ?_
          rw [ih1, ih2, ih3]
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun t => t.testBit i) heq
          simp only [Nat.testBit_xor] at hi ⊢
          revert hi
          suffices ∀ x1 x2 x3 x4 x5 x6 : Bool,
              (x1 ^^ x2) = ((x3 ^^ x4) ^^ x5) →
              x1 = (((x3 ^^ x6) ^^ (x4 ^^ x2)) ^^ (x5 ^^ x6)) by
            exact this _ _ _ _ _ _
          decide
        · refine nimMul_ne_excl hx' hgt_yz ?_
          rw [ih1, ih2, ih3]
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun t => t.testBit i) heq
          simp only [Nat.testBit_xor] at hi ⊢
          revert hi
          suffices ∀ x1 x2 x3 x4 x5 x6 : Bool,
              (x1 ^^ x2) = ((x3 ^^ x4) ^^ x5) →
              (x4 ^^ x2) = (((x5 ^^ x6) ^^ x1) ^^ (x3 ^^ x6)) by
            exact this _ _ _ _ _ _
          decide
      · obtain ⟨x', hx', z', hz', heq⟩ := exists_excl_of_lt hu
        have hne : y ^^^ z' ≠ y ^^^ z := fun h => by
          rw [xor_cancel_left_iff] at h; omega
        have ih1 := ih (x' + y + z) (by omega) x' y z rfl
        have ih2 := ih (x + y + z') (by omega) x y z' rfl
        have ih3 := ih (x' + y + z') (by omega) x' y z' rfl
        rcases lt_or_gt_of_ne hne with hlt_yz | hgt_yz
        · refine nimMul_ne_excl hx' hlt_yz ?_
          rw [ih1, ih2, ih3]
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun t => t.testBit i) heq
          simp only [Nat.testBit_xor] at hi ⊢
          revert hi
          suffices ∀ x1 x2 x3 x4 x5 x6 : Bool,
              (x1 ^^ x2) = ((x3 ^^ x4) ^^ x5) →
              x1 = (((x6 ^^ x3) ^^ (x2 ^^ x4)) ^^ (x6 ^^ x5)) by
            exact this _ _ _ _ _ _
          decide
        · refine nimMul_ne_excl hx' hgt_yz ?_
          rw [ih1, ih2, ih3]
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun t => t.testBit i) heq
          simp only [Nat.testBit_xor] at hi ⊢
          revert hi
          suffices ∀ x1 x2 x3 x4 x5 x6 : Bool,
              (x1 ^^ x2) = ((x3 ^^ x4) ^^ x5) →
              (x2 ^^ x4) = (((x6 ^^ x5) ^^ x1) ^^ (x6 ^^ x3)) by
            exact this _ _ _ _ _ _
          decide

private lemma nimMul_xor_left (x y z : ℕ) :
    nimMul (x ^^^ y) z = nimMul x z ^^^ nimMul y z := by
  rw [nimMul_comm (x ^^^ y) z, nimMul_xor_right, nimMul_comm z x, nimMul_comm z y]

private lemma nimMul_assoc (x y z : ℕ) :
    nimMul (nimMul x y) z = nimMul x (nimMul y z) := by
  have hle : ∀ s x y z : ℕ, x + y + z ≤ s →
      (∀ x1 y1 z1 : ℕ, x1 + y1 + z1 < x + y + z →
        nimMul (nimMul x1 y1) z1 = nimMul x1 (nimMul y1 z1)) →
      nimMul (nimMul x y) z ≤ nimMul x (nimMul y z) := by
    intro s x y z _ ih
    refine nimMul_le_of_not_excl fun u hu z' hz' heq => ?_
    obtain ⟨x', hx', y', hy', hu_eq⟩ := exists_excl_of_lt hu
    rw [hu_eq, nimMul_xor_left, nimMul_xor_left, nimMul_xor_left, nimMul_xor_left] at heq
    rw [ih x' y z (by omega), ih x y' z (by omega), ih x' y' z (by omega),
      ih x y z' (by omega), ih x' y z' (by omega), ih x y' z' (by omega),
      ih x' y' z' (by omega)] at heq
    let w := nimMul y' z ^^^ nimMul y z' ^^^ nimMul y' z'
    have hw_ne : w ≠ nimMul y z := (nimMul_ne_excl hy' hz').symm
    have hxw : nimMul x w = nimMul x (nimMul y' z) ^^^ nimMul x (nimMul y z') ^^^
        nimMul x (nimMul y' z') := by
      simp only [w, nimMul_xor_right]
    have hx'w : nimMul x' w = nimMul x' (nimMul y' z) ^^^ nimMul x' (nimMul y z') ^^^
        nimMul x' (nimMul y' z') := by
      simp only [w, nimMul_xor_right]
    rcases lt_or_gt_of_ne hw_ne with hw_lt | hw_gt
    · refine nimMul_ne_excl hx' hw_lt ?_
      rw [hxw, hx'w]
      apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun t => t.testBit i) heq
      simp only [Nat.testBit_xor] at hi ⊢
      revert hi
      suffices ∀ b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
          b1 = ((((b2 ^^ b3) ^^ b4) ^^ b5) ^^ (((b6 ^^ b7) ^^ b8))) →
          b1 = ((b2 ^^ ((b3 ^^ b5) ^^ b7)) ^^ ((b4 ^^ b6) ^^ b8)) by
        exact this _ _ _ _ _ _ _ _
      decide
    · refine nimMul_ne_excl hx' hw_gt ?_
      rw [hxw, hx'w]
      apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun t => t.testBit i) heq
      simp only [Nat.testBit_xor] at hi ⊢
      revert hi
      suffices ∀ b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
          b1 = ((((b2 ^^ b3) ^^ b4) ^^ b5) ^^ (((b6 ^^ b7) ^^ b8))) →
          ((b3 ^^ b5) ^^ b7) = (((b4 ^^ b6) ^^ b8 ^^ b1) ^^ b2) by
        exact this _ _ _ _ _ _ _ _
      decide
  induction hs : x + y + z using Nat.strong_induction_on generalizing x y z with
  | h s ih =>
    subst hs
    apply le_antisymm
    · exact hle (x + y + z) x y z le_rfl (fun x1 y1 z1 hlt => ih _ hlt x1 y1 z1 rfl)
    · have hzyx := hle (z + y + x) z y x le_rfl (fun x1 y1 z1 hlt =>
        ih _ (by omega) x1 y1 z1 rfl)
      rw [nimMul_comm (nimMul z y) x, nimMul_comm z y] at hzyx
      rw [nimMul_comm z (nimMul y x), nimMul_comm y x] at hzyx
      exact hzyx

/-! ### Part 3: Conway's Fermat 2-power theorem -/

private def F (k : ℕ) : ℕ := 2 ^ (2 ^ k)
private def H (k : ℕ) : ℕ := 2 ^ (2 ^ k - 1)

private lemma F_succ (k : ℕ) : F (k + 1) = F k * F k := by
  simp only [F, pow_succ, mul_two, pow_add]

private lemma H_succ (k : ℕ) : H (k + 1) = F k * H k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hexp : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
    rw [pow_succ, mul_two]; omega
  unfold H F
  rw [hexp, pow_add]

private lemma F_eq_two_mul_H (k : ℕ) : F k = 2 * H k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hexp : 2 ^ k = 1 + (2 ^ k - 1) := by omega
  unfold F H
  conv_lhs => rw [hexp, pow_add, pow_one]

private lemma H_lt_F (k : ℕ) : H k < F k := by
  have := F_eq_two_mul_H k
  have hpos : 0 < H k := Nat.two_pow_pos _
  omega

private lemma F_pos (k : ℕ) : 0 < F k := Nat.two_pow_pos _
private lemma H_pos (k : ℕ) : 0 < H k := Nat.two_pow_pos _

private lemma nimMul_injOn_range {B : ℕ} (_hclosed : ∀ a < B, ∀ b < B, nimMul a b < B)
    {z : ℕ} (hz : 0 < z) :
    Set.InjOn (nimMul z) (Finset.range B : Set ℕ) := by
  intro a ha b hb heq
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  have hnz : 0 < a ^^^ b := Nat.pos_of_ne_zero fun h0 => hne ((xor_eq_zero_iff a b).mp h0)
  have hpos := nimMul_pos hz hnz
  rw [nimMul_xor_right, heq, Nat.xor_self] at hpos
  omega

private lemma nimMul_surj_range {B : ℕ} (hclosed : ∀ a < B, ∀ b < B, nimMul a b < B)
    {z : ℕ} (hz_pos : 0 < z) (hz_lt : z < B) :
    ∀ r < B, ∃ a < B, nimMul a z = r := by
  have hinj : Set.InjOn (nimMul z) (Finset.range B : Set ℕ) := nimMul_injOn_range hclosed hz_pos
  have himg_sub : (Finset.range B).image (nimMul z) ⊆ Finset.range B := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_range] at hx ⊢
    exact hclosed z hz_lt x hx
  have hcard : ((Finset.range B).image (nimMul z)).card = (Finset.range B).card :=
    Finset.card_image_of_injOn hinj
  have himg_eq : (Finset.range B).image (nimMul z) = Finset.range B :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [hcard])
  intro r hr
  have hr_mem : r ∈ (Finset.range B).image (nimMul z) := by rw [himg_eq, Finset.mem_range]; exact hr
  rw [Finset.mem_image] at hr_mem
  rcases hr_mem with ⟨a, ha, ha_eq⟩
  rw [Finset.mem_range] at ha
  exact ⟨a, ha, by rw [nimMul_comm, ha_eq]⟩

private lemma nimMul_sq_injOn_range {B : ℕ} (_hclosed : ∀ a < B, ∀ b < B, nimMul a b < B) :
    Set.InjOn (fun a => nimMul a a) (Finset.range B : Set ℕ) := by
  intro a ha b hb heq
  dsimp only at heq
  by_contra hne
  have hnz : 0 < a ^^^ b := Nat.pos_of_ne_zero fun h0 => hne ((xor_eq_zero_iff a b).mp h0)
  have hpos := nimMul_pos hnz hnz
  have hsq : nimMul (a ^^^ b) (a ^^^ b) = nimMul a a ^^^ nimMul b b := by
    rw [nimMul_xor_left, nimMul_xor_right, nimMul_xor_right]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, nimMul_comm a b]
    cases (nimMul a a).testBit i <;> cases (nimMul b a).testBit i <;>
      cases (nimMul b b).testBit i <;> rfl
  rw [hsq, heq, Nat.xor_self] at hpos
  omega

private lemma nimMul_sq_surj_range {B : ℕ} (hclosed : ∀ a < B, ∀ b < B, nimMul a b < B) :
    ∀ r < B, ∃ a < B, nimMul a a = r := by
  have hinj := nimMul_sq_injOn_range hclosed
  have himg_sub : (Finset.range B).image (fun a => nimMul a a) ⊆ Finset.range B := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_range] at hx ⊢
    exact hclosed x hx x hx
  have hcard : ((Finset.range B).image (fun a => nimMul a a)).card = (Finset.range B).card :=
    Finset.card_image_of_injOn hinj
  have himg_eq : (Finset.range B).image (fun a => nimMul a a) = Finset.range B :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [hcard])
  intro r hr
  have hr_mem : r ∈ (Finset.range B).image (fun a => nimMul a a) := by
    rw [himg_eq, Finset.mem_range]; exact hr
  rw [Finset.mem_image] at hr_mem
  rcases hr_mem with ⟨a, ha, ha_eq⟩
  exact ⟨a, Finset.mem_range.mp ha, ha_eq⟩

private lemma fermat_step_mul_left {B : ℕ} (e : ℕ) (hB : B = 2 ^ e)
    (hclosed : ∀ a < B, ∀ b < B, nimMul a b < B) :
    ∀ x < B, nimMul B x = B * x := by
  intro x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    apply le_antisymm
    · refine nimMul_le_of_not_excl fun a' ha' x' hx' heq => ?_
      have hlt : (nimMul a' x ^^^ nimMul a' x') < B := by
        rw [hB]
        exact xor_lt_two_pow e _ _ (hB ▸ hclosed a' ha' x hx) (hB ▸ hclosed a' ha' x' (lt_trans hx' hx))
      have hre : nimMul a' x ^^^ nimMul B x' ^^^ nimMul a' x' =
          nimMul B x' ^^^ (nimMul a' x ^^^ nimMul a' x') := by
        rw [Nat.xor_comm (nimMul a' x), Nat.xor_assoc]
      rw [hre, ih x' hx' (lt_trans hx' hx), hB] at heq
      rw [pow_two_mul_add_xor e x' _ (hB ▸ hlt), ← hB] at heq
      have hbd : B * x' + (nimMul a' x ^^^ nimMul a' x') < B * (x' + 1) := by
        rw [mul_add, mul_one]; omega
      have hle : B * (x' + 1) ≤ B * x := Nat.mul_le_mul_left B hx'
      omega
    · by_contra hlt
      have hlt' : nimMul B x < B * x := not_le.mp hlt
      have hBpos : 0 < B := by rw [hB]; exact Nat.two_pow_pos e
      let x' := nimMul B x / B
      let r := nimMul B x % B
      have hx' : x' < x := (Nat.div_lt_iff_lt_mul hBpos).mpr (by rw [mul_comm]; exact hlt')
      have hr : r < B := Nat.mod_lt _ hBpos
      have hdecomp : nimMul B x = B * x' + r := (Nat.div_add_mod (nimMul B x) B).symm
      have hx_xor : 0 < x ^^^ x' := Nat.pos_of_ne_zero fun h0 => by
        rw [xor_eq_zero_iff] at h0; omega
      have hx_lt : x ^^^ x' < B := by
        rw [hB]; exact xor_lt_two_pow e x x' (hB ▸ hx) (hB ▸ (lt_trans hx' hx))
      obtain ⟨a', ha', ha_eq⟩ := nimMul_surj_range hclosed hx_xor hx_lt r hr
      have hmem : nimMul B x ∈ excl B x := by
        rw [mem_excl_iff]
        refine ⟨a', ha', x', hx', ?_⟩
        rw [ih x' hx' (lt_trans hx' hx), hdecomp]
        have hre : nimMul a' x ^^^ B * x' ^^^ nimMul a' x' =
            B * x' ^^^ (nimMul a' x ^^^ nimMul a' x') := by
          rw [Nat.xor_comm (nimMul a' x), Nat.xor_assoc]
        rw [hre, ← nimMul_xor_right, ha_eq, hB, pow_two_mul_add_xor e x' r (hB ▸ hr), ← hB]
      rw [nimMul_eq_mex] at hmem
      exact mex_notMem (excl B x) hmem

private lemma xor_sq_add_self (a b : ℕ) :
    (nimMul (a ^^^ b) (a ^^^ b) ^^^ (a ^^^ b)) =
      (nimMul a a ^^^ a) ^^^ (nimMul b b ^^^ b) := by
  rw [nimMul_xor_left, nimMul_xor_right, nimMul_xor_right]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, nimMul_comm a b]
  cases (nimMul a a).testBit i <;> cases (nimMul b a).testBit i <;>
    cases (nimMul b b).testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

private lemma fermat_all (k : ℕ) :
    (∀ a < F k, ∀ b < F k, nimMul a b < F k) ∧
    (∀ x < F k, nimMul (F k) x = F k * x) ∧
    (nimMul (F k) (F k) = F k ^^^ H k) ∧
    (∀ a < F k, nimMul a a ^^^ a ≠ H k) ∧
    (∀ r < H k, ∃ a < F k, nimMul a a ^^^ a = r) := by
  induction k with
  | zero =>
    have hF0 : F 0 = 2 := by simp [F]
    have hH0 : H 0 = 1 := by simp [H]
    have hc : ∀ a < F 0, ∀ b < F 0, nimMul a b < F 0 := by
      intro a ha b hb
      rw [hF0] at ha hb ⊢
      interval_cases a <;> interval_cases b
      · rw [nimMul_zero_left]; omega
      · rw [nimMul_zero_left]; omega
      · rw [nimMul_one_left]; omega
      · rw [nimMul_one_left]; omega
    have hm : ∀ x < F 0, nimMul (F 0) x = F 0 * x :=
      fermat_step_mul_left 1 (by simp [F]) hc
    have h22 : nimMul 2 2 = 3 := by
      apply le_antisymm
      · refine nimMul_le_of_not_excl fun a' ha' b' hb' => ?_
        interval_cases a' <;> interval_cases b' <;>
          simp [nimMul_zero_left, nimMul_zero_right, nimMul_one_left, nimMul_one_right]
      · by_contra hlt
        have hlt' : nimMul 2 2 < 3 := not_le.mp hlt
        have hm0 : 0 ∈ excl 2 2 := (mem_excl_iff 2 2 0).mpr ⟨0, by omega, 0, by omega,
          by simp [nimMul_zero_left, nimMul_zero_right]⟩
        have hm1 : 1 ∈ excl 2 2 := (mem_excl_iff 2 2 1).mpr ⟨1, by omega, 1, by omega,
          by simp [nimMul_one_left, nimMul_one_right]⟩
        have hm2 : 2 ∈ excl 2 2 := (mem_excl_iff 2 2 2).mpr ⟨0, by omega, 1, by omega,
          by simp [nimMul_zero_left, nimMul_one_right]⟩
        have hmem : nimMul 2 2 ∈ excl 2 2 := by
          have : nimMul 2 2 = 0 ∨ nimMul 2 2 = 1 ∨ nimMul 2 2 = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0]; exact hm0
          · rw [h1]; exact hm1
          · rw [h2]; exact hm2
        rw [nimMul_eq_mex] at hmem
        exact mex_notMem (excl 2 2) hmem
    have hsq : nimMul (F 0) (F 0) = F 0 ^^^ H 0 := by
      rw [hF0, hH0, h22]; decide
    have hnot : ∀ a < F 0, nimMul a a ^^^ a ≠ H 0 := by
      intro a ha
      rw [hF0] at ha; rw [hH0]
      interval_cases a <;> simp [nimMul_zero_left, nimMul_one_left]
    have hltH : ∀ r < H 0, ∃ a < F 0, nimMul a a ^^^ a = r := by
      intro r hr
      rw [hH0] at hr
      have : r = 0 := by omega
      subst this
      exact ⟨0, by rw [hF0]; omega, by simp [nimMul_zero_left]⟩
    exact ⟨hc, hm, hsq, hnot, hltH⟩
  | succ k ih =>
    rcases ih with ⟨hc0, hm0, hsq0, hnot0, hltH0⟩
    let B₀ := F k
    let H₀ := H k
    let B₁ := F (k + 1)
    let H₁ := H (k + 1)
    have hB1 : B₁ = B₀ * B₀ := F_succ k
    have hH1 : H₁ = B₀ * H₀ := H_succ k
    have hB0_pos : 0 < B₀ := F_pos k
    have hc1 : ∀ a < B₁, ∀ b < B₁, nimMul a b < B₁ := by
      intro a ha b hb
      let a₁ := a / B₀; let a₀ := a % B₀
      let b₁ := b / B₀; let b₀ := b % B₀
      have ha₁ : a₁ < B₀ := (Nat.div_lt_iff_lt_mul hB0_pos).mpr (by rw [← hB1]; exact ha)
      have hb₁ : b₁ < B₀ := (Nat.div_lt_iff_lt_mul hB0_pos).mpr (by rw [← hB1]; exact hb)
      have ha₀ : a₀ < B₀ := Nat.mod_lt _ hB0_pos
      have hb₀ : b₀ < B₀ := Nat.mod_lt _ hB0_pos
      have ha_eq : a = nimMul B₀ a₁ ^^^ a₀ := by
        rw [hm0 a₁ ha₁]
        change a = 2 ^ (2 ^ k) * a₁ ^^^ a₀
        rw [pow_two_mul_add_xor (2 ^ k) a₁ a₀ ha₀]
        exact (Nat.div_add_mod a (2 ^ (2 ^ k))).symm
      have hb_eq : b = nimMul B₀ b₁ ^^^ b₀ := by
        rw [hm0 b₁ hb₁]
        change b = 2 ^ (2 ^ k) * b₁ ^^^ b₀
        rw [pow_two_mul_add_xor (2 ^ k) b₁ b₀ hb₀]
        exact (Nat.div_add_mod b (2 ^ (2 ^ k))).symm
      have hmul : nimMul a b =
          (nimMul B₀ (nimMul a₁ b₁) ^^^ nimMul H₀ (nimMul a₁ b₁)) ^^^
          (nimMul B₀ (nimMul a₁ b₀ ^^^ nimMul a₀ b₁) ^^^ nimMul a₀ b₀) := by
        rw [ha_eq, hb_eq]
        simp only [nimMul_xor_left, nimMul_xor_right]
        have t1 : nimMul (nimMul B₀ a₁) (nimMul B₀ b₁) =
            nimMul B₀ (nimMul a₁ b₁) ^^^ nimMul H₀ (nimMul a₁ b₁) := by
          have : nimMul (nimMul B₀ a₁) (nimMul B₀ b₁) =
              nimMul (nimMul B₀ B₀) (nimMul a₁ b₁) := by
            rw [nimMul_assoc, nimMul_comm a₁ (nimMul B₀ b₁), nimMul_assoc,
              nimMul_comm b₁ a₁, ← nimMul_assoc]
          rw [this, hsq0, nimMul_xor_left]
        have t2 : nimMul (nimMul B₀ a₁) b₀ = nimMul B₀ (nimMul a₁ b₀) := nimMul_assoc _ _ _
        have t3 : nimMul a₀ (nimMul B₀ b₁) = nimMul B₀ (nimMul a₀ b₁) := by
          rw [← nimMul_assoc, nimMul_comm a₀ B₀, nimMul_assoc]
        rw [t1, t2, t3]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases (nimMul B₀ (nimMul a₁ b₁)).testBit i <;>
          cases (nimMul H₀ (nimMul a₁ b₁)).testBit i <;>
          cases (nimMul B₀ (nimMul a₁ b₀)).testBit i <;>
          cases (nimMul B₀ (nimMul a₀ b₁)).testBit i <;>
          cases (nimMul a₀ b₀).testBit i <;> rfl
      rw [hmul]
      have p1 : nimMul B₀ (nimMul a₁ b₁) < B₁ := by
        rw [hm0 _ (hc0 a₁ ha₁ b₁ hb₁), hB1]
        exact Nat.mul_lt_mul_of_pos_left (hc0 a₁ ha₁ b₁ hb₁) hB0_pos
      have p2 : nimMul H₀ (nimMul a₁ b₁) < B₁ := by
        have := hc0 H₀ (H_lt_F k) _ (hc0 a₁ ha₁ b₁ hb₁)
        have hle : B₀ ≤ B₁ := by rw [hB1]; exact Nat.le_mul_of_pos_right B₀ hB0_pos
        exact lt_of_lt_of_le this hle
      have p3 : nimMul B₀ (nimMul a₁ b₀ ^^^ nimMul a₀ b₁) < B₁ := by
        have hxor : nimMul a₁ b₀ ^^^ nimMul a₀ b₁ < B₀ := by
          dsimp [B₀, F]
          exact xor_lt_two_pow (2 ^ k) _ _ (hc0 a₁ ha₁ b₀ hb₀) (hc0 a₀ ha₀ b₁ hb₁)
        rw [hm0 _ hxor, hB1]
        exact Nat.mul_lt_mul_of_pos_left hxor hB0_pos
      have p4 : nimMul a₀ b₀ < B₁ := by
        have hle : B₀ ≤ B₁ := by rw [hB1]; exact Nat.le_mul_of_pos_right B₀ hB0_pos
        exact lt_of_lt_of_le (hc0 a₀ ha₀ b₀ hb₀) hle
      dsimp [B₁, F] at p1 p2 p3 p4 ⊢
      exact xor_lt_two_pow (2 ^ (k + 1)) _ _
        (xor_lt_two_pow (2 ^ (k + 1)) _ _ p1 p2)
        (xor_lt_two_pow (2 ^ (k + 1)) _ _ p3 p4)
    have hm1 : ∀ x < B₁, nimMul B₁ x = B₁ * x :=
      fermat_step_mul_left (2 ^ (k + 1)) rfl hc1
    have hf_step : ∀ a < B₁,
        nimMul a a ^^^ a =
          B₀ * (nimMul (a / B₀) (a / B₀) ^^^ (a / B₀)) +
          (nimMul H₀ (nimMul (a / B₀) (a / B₀)) ^^^
            (nimMul (a % B₀) (a % B₀) ^^^ (a % B₀))) := by
      intro a ha
      let u := a / B₀; let v := a % B₀
      have hu : u < B₀ := (Nat.div_lt_iff_lt_mul hB0_pos).mpr (by rw [← hB1]; exact ha)
      have hv : v < B₀ := Nat.mod_lt _ hB0_pos
      have ha_eq : a = nimMul B₀ u ^^^ v := by
        rw [hm0 u hu]
        change a = 2 ^ (2 ^ k) * u ^^^ v
        rw [pow_two_mul_add_xor (2 ^ k) u v hv]
        exact (Nat.div_add_mod a (2 ^ (2 ^ k))).symm
      conv_lhs => rw [ha_eq, xor_sq_add_self]
      have hsq_Bu : nimMul (nimMul B₀ u) (nimMul B₀ u) =
          nimMul B₀ (nimMul u u) ^^^ nimMul H₀ (nimMul u u) := by
        have : nimMul (nimMul B₀ u) (nimMul B₀ u) =
            nimMul (nimMul B₀ B₀) (nimMul u u) := by
          rw [nimMul_assoc, nimMul_comm u (nimMul B₀ u), nimMul_assoc,
            nimMul_comm u u, ← nimMul_assoc]
        rw [this, hsq0, nimMul_xor_left]
      rw [hsq_Bu, hm0 u hu, hm0 (nimMul u u) (hc0 u hu u hu)]
      have hre : (B₀ * nimMul u u ^^^ nimMul H₀ (nimMul u u) ^^^ B₀ * u) ^^^
          (nimMul v v ^^^ v) =
          (B₀ * (nimMul u u ^^^ u)) ^^^
          (nimMul H₀ (nimMul u u) ^^^ (nimMul v v ^^^ v)) := by
        have hBu : B₀ * (nimMul u u ^^^ u) = B₀ * nimMul u u ^^^ B₀ * u := by
          rw [← hm0 _ (xor_lt_two_pow (2 ^ k) _ _ (hc0 u hu u hu) hu),
            nimMul_xor_right, hm0 _ (hc0 u hu u hu), hm0 _ hu]
        rw [hBu]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases (B₀ * nimMul u u).testBit i <;>
          cases (nimMul H₀ (nimMul u u)).testBit i <;>
          cases (B₀ * u).testBit i <;>
          cases (nimMul v v).testBit i <;> cases v.testBit i <;> rfl
      rw [hre]
      have hrem_lt : nimMul H₀ (nimMul u u) ^^^ (nimMul v v ^^^ v) < B₀ := by
        have h1 : nimMul H₀ (nimMul u u) < B₀ := hc0 H₀ (H_lt_F k) _ (hc0 u hu u hu)
        have h2 : nimMul v v ^^^ v < B₀ := by
          dsimp [B₀, F]
          exact xor_lt_two_pow (2 ^ k) _ _ (hc0 v hv v hv) hv
        dsimp [B₀, F] at h1 h2 ⊢
        exact xor_lt_two_pow (2 ^ k) _ _ h1 h2
      dsimp [B₀, F]
      exact pow_two_mul_add_xor (2 ^ k) (nimMul u u ^^^ u) _ hrem_lt
    have hnot1 : ∀ a < B₁, nimMul a a ^^^ a ≠ H₁ := by
      intro a ha heq
      rw [hf_step a ha, hH1] at heq
      have hrem_lt : nimMul H₀ (nimMul (a / B₀) (a / B₀)) ^^^
          (nimMul (a % B₀) (a % B₀) ^^^ (a % B₀)) < B₀ := by
        have ha1 : a / B₀ < B₀ := (Nat.div_lt_iff_lt_mul hB0_pos).mpr (by rw [← hB1]; exact ha)
        have ha0 : a % B₀ < B₀ := Nat.mod_lt _ hB0_pos
        have h1 := hc0 H₀ (H_lt_F k) _ (hc0 _ ha1 _ ha1)
        have h2 : nimMul (a % B₀) (a % B₀) ^^^ (a % B₀) < B₀ := by
          dsimp [B₀, F]
          exact xor_lt_two_pow (2 ^ k) _ _ (hc0 _ ha0 _ ha0) ha0
        dsimp [B₀, F] at h1 h2 ⊢
        exact xor_lt_two_pow (2 ^ k) _ _ h1 h2
      have hdiv := congrArg (· / B₀) heq
      rw [Nat.mul_add_div hB0_pos, Nat.div_eq_of_lt hrem_lt, add_zero,
        Nat.mul_div_right _ hB0_pos] at hdiv
      have ha1 : a / B₀ < B₀ := (Nat.div_lt_iff_lt_mul hB0_pos).mpr (by rw [← hB1]; exact ha)
      exact hnot0 (a / B₀) ha1 hdiv
    have hltH1 : ∀ r < H₁, ∃ a < B₁, nimMul a a ^^^ a = r := by
      let f : ℕ → ℕ := fun x => nimMul x x ^^^ x
      have hf1 : f 1 = 0 := by simp [f, nimMul_one_left]
      have hf_flip : ∀ x, f (x ^^^ 1) = f x := fun x => by
        change (nimMul (x ^^^ 1) (x ^^^ 1) ^^^ (x ^^^ 1)) = nimMul x x ^^^ x
        have hf1' : nimMul 1 1 ^^^ 1 = 0 := hf1
        rw [xor_sq_add_self, hf1', Nat.xor_zero]
      let E := (Finset.range B₀).filter fun v => v % 2 = 0
      have hE_eq : E = (Finset.range H₀).image (2 * ·) := by
        ext v
        simp only [E, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        have hB0_2H : B₀ = 2 * H₀ := F_eq_two_mul_H k
        constructor
        · rintro ⟨hvB, hv2⟩
          refine ⟨v / 2, ?_, ?_⟩ <;> omega
        · rintro ⟨m, hm, rfl⟩
          exact ⟨by omega, by omega⟩
      have hE_card : E.card = H₀ := by
        rw [hE_eq, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
      have hf_inj : Set.InjOn f (E : Set ℕ) := by
        intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, E] at hx hy
        have hf0 : f (x ^^^ y) = 0 := by
          dsimp [f] at hxy ⊢
          rw [xor_sq_add_self, hxy, Nat.xor_self]
        have hmul0 : nimMul (x ^^^ y) ((x ^^^ y) ^^^ 1) = 0 := by
          rw [nimMul_xor_right, nimMul_one_right]
          exact hf0
        have hor : x ^^^ y = 0 ∨ (x ^^^ y) ^^^ 1 = 0 := by
          by_contra hboth
          have h1 : x ^^^ y ≠ 0 := fun h => hboth (Or.inl h)
          have h2 : (x ^^^ y) ^^^ 1 ≠ 0 := fun h => hboth (Or.inr h)
          have hpos := nimMul_pos (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2)
          omega
        rcases hor with h0 | h1
        · exact (xor_eq_zero_iff x y).mp h0
        · exfalso
          have hxy1 : x ^^^ y = 1 := (xor_eq_zero_iff (x ^^^ y) 1).mp h1
          have hmod := xor_mod_two x y
          rw [hxy1, hx.2, hy.2] at hmod
          simp at hmod
      let S := E.image f
      have hS_sub : S ⊆ Finset.range B₀ := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at hv
        rw [Finset.mem_range]
        dsimp [f, B₀, F] at hv ⊢
        exact xor_lt_two_pow (2 ^ k) _ _ (hc0 v hv.1 v hv.1) hv.1
      have hS_card : S.card = H₀ := by rw [Finset.card_image_of_injOn hf_inj, hE_card]
      let T := S.image (· ^^^ H₀)
      have hT_sub : T ⊆ Finset.range B₀ := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        have hy_lt := Finset.mem_range.mp (hS_sub hy)
        rw [Finset.mem_range]
        have hH_lt : H₀ < B₀ := H_lt_F k
        dsimp [B₀, F] at hy_lt hH_lt ⊢
        exact xor_lt_two_pow (2 ^ k) y H₀ hy_lt hH_lt
      have hT_card : T.card = H₀ := by
        rw [Finset.card_image_of_injective _ (fun x y h => (xor_cancel_right_iff x y H₀).mp h),
          hS_card]
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro z hzS hzT
        rw [Finset.mem_image] at hzS hzT
        rcases hzS with ⟨v₁, hv₁, rfl⟩
        rcases hzT with ⟨y, hyS, hy_eq⟩
        rw [Finset.mem_image] at hyS
        rcases hyS with ⟨v₂, hv₂, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at hv₁ hv₂
        have hv12_lt : v₁ ^^^ v₂ < B₀ := by
          dsimp [B₀, F] at hv₁ hv₂ ⊢
          exact xor_lt_two_pow (2 ^ k) v₁ v₂ hv₁.1 hv₂.1
        have hf_eq : f (v₁ ^^^ v₂) = H₀ := by
          dsimp [f] at hy_eq ⊢
          rw [xor_sq_add_self, ← hy_eq, Nat.xor_comm _ H₀, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        exact hnot0 (v₁ ^^^ v₂) hv12_lt hf_eq
      have hST_eq : S ∪ T = Finset.range B₀ := by
        apply Finset.eq_of_subset_of_card_le (Finset.union_subset hS_sub hT_sub)
        rw [Finset.card_union_of_disjoint hdisj, hS_card, hT_card, Finset.card_range]
        have hB0_2H : B₀ = 2 * H₀ := F_eq_two_mul_H k
        omega
      intro r hr
      let r₁ := r / B₀; let r₀ := r % B₀
      have hr₁ : r₁ < H₀ := (Nat.div_lt_iff_lt_mul hB0_pos).mpr (by rw [mul_comm, ← hH1]; exact hr)
      have hr₀ : r₀ < B₀ := Nat.mod_lt _ hB0_pos
      obtain ⟨u, hu, hu_eq⟩ := hltH0 r₁ hr₁
      let w := r₀ ^^^ nimMul H₀ (nimMul u u)
      have hw_lt : w < B₀ := by
        have := hc0 H₀ (H_lt_F k) _ (hc0 u hu u hu)
        dsimp [w, B₀, F] at hr₀ this ⊢
        exact xor_lt_two_pow (2 ^ k) r₀ _ hr₀ this
      have hw_mem : w ∈ S ∪ T := by rw [hST_eq, Finset.mem_range]; exact hw_lt
      rw [Finset.mem_union] at hw_mem
      rcases hw_mem with hwS | hwT
      · rw [Finset.mem_image] at hwS
        rcases hwS with ⟨v, hvE, hv_eq⟩
        have hv : v < B₀ := (Finset.mem_range.mp (Finset.mem_filter.mp hvE).1)
        refine ⟨B₀ * u + v, ?_, ?_⟩
        · have : B₀ * u + v < B₀ * (u + 1) := by rw [mul_add, mul_one]; omega
          have : B₀ * (u + 1) ≤ B₀ * B₀ := Nat.mul_le_mul_left B₀ hu
          rw [hB1]; omega
        · have hdiv : (B₀ * u + v) / B₀ = u := by
            rw [Nat.mul_add_div hB0_pos, Nat.div_eq_of_lt hv, add_zero]
          have hmod : (B₀ * u + v) % B₀ = v := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
          have ha_lt : B₀ * u + v < B₁ := by
            have : B₀ * u + v < B₀ * (u + 1) := by rw [mul_add, mul_one]; omega
            have : B₀ * (u + 1) ≤ B₀ * B₀ := Nat.mul_le_mul_left B₀ hu
            rw [hB1]; omega
          rw [hf_step (B₀ * u + v) ha_lt, hdiv, hmod, hu_eq]
          have hv_eq' : nimMul v v ^^^ v = r₀ ^^^ nimMul H₀ (nimMul u u) := hv_eq
          rw [hv_eq', Nat.xor_comm r₀, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          exact Nat.div_add_mod r B₀
      · rw [Finset.mem_image] at hwT
        rcases hwT with ⟨y, hyS, hy_eq⟩
        rw [Finset.mem_image] at hyS
        rcases hyS with ⟨v, hvE, hv_eq⟩
        have hv : v < B₀ := (Finset.mem_range.mp (Finset.mem_filter.mp hvE).1)
        let u' := u ^^^ 1
        have hu' : u' < B₀ := by
          have h1 : 1 < B₀ := by
            have := F_eq_two_mul_H k
            have := H_pos k
            omega
          dsimp [u', B₀, F] at hu h1 ⊢
          exact xor_lt_two_pow (2 ^ k) u 1 hu h1
        have ha_lt : B₀ * u' + v < B₁ := by
          have : B₀ * u' + v < B₀ * (u' + 1) := by rw [mul_add, mul_one]; omega
          have : B₀ * (u' + 1) ≤ B₀ * B₀ := Nat.mul_le_mul_left B₀ hu'
          rw [hB1]; omega
        refine ⟨B₀ * u' + v, ha_lt, ?_⟩
        have hdiv : (B₀ * u' + v) / B₀ = u' := by
          rw [Nat.mul_add_div hB0_pos, Nat.div_eq_of_lt hv, add_zero]
        have hmod : (B₀ * u' + v) % B₀ = v := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
        have hu'_f : nimMul u' u' ^^^ u' = r₁ := by
          change f (u ^^^ 1) = r₁
          rw [hf_flip u]
          exact hu_eq
        have hu'_sq : nimMul u' u' = nimMul u u ^^^ 1 := by
          dsimp [u']
          rw [nimMul_xor_left, nimMul_xor_right, nimMul_xor_right, nimMul_one_left, nimMul_one_right,
            nimMul_one_left]
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_xor]
          cases (nimMul u u).testBit i <;> cases u.testBit i <;> cases (1 : ℕ).testBit i <;> rfl
        have hy_wH : y = w ^^^ H₀ := by rw [← hy_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hv_eq' : nimMul v v ^^^ v = (r₀ ^^^ nimMul H₀ (nimMul u u)) ^^^ H₀ := by
          rw [← hy_wH]; exact hv_eq
        rw [hf_step (B₀ * u' + v) ha_lt, hdiv, hmod, hu'_f, hu'_sq, nimMul_xor_right, nimMul_one_right,
          hv_eq']
        have hcancel : (nimMul H₀ (nimMul u u) ^^^ H₀) ^^^
            ((r₀ ^^^ nimMul H₀ (nimMul u u)) ^^^ H₀) = r₀ := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_xor]
          cases (nimMul H₀ (nimMul u u)).testBit i <;> cases H₀.testBit i <;>
            cases r₀.testBit i <;> rfl
        rw [hcancel]
        exact Nat.div_add_mod r B₀
    have hsq1 : nimMul B₁ B₁ = B₁ ^^^ H₁ := by
      have hBH_add : B₁ ^^^ H₁ = B₁ + H₁ := by
        dsimp [B₁, F]
        have h := pow_two_mul_add_xor (2 ^ (k + 1)) 1 H₁ (H_lt_F (k + 1))
        simpa using h
      apply le_antisymm
      · refine nimMul_le_of_not_excl fun a' ha' b' hb' heq => ?_
        have hxlt : a' ^^^ b' < B₁ := by
          dsimp [B₁, F] at ha' hb' ⊢
          exact xor_lt_two_pow (2 ^ (k + 1)) a' b' ha' hb'
        have hre : nimMul a' B₁ ^^^ nimMul B₁ b' ^^^ nimMul a' b' =
            B₁ * (a' ^^^ b') + nimMul a' b' := by
          rw [nimMul_comm a' B₁, ← nimMul_xor_right, hm1 _ hxlt]
          have hrem : nimMul a' b' < B₁ := hc1 a' ha' b' hb'
          dsimp [B₁, F] at hrem ⊢
          exact pow_two_mul_add_xor (2 ^ (k + 1)) (a' ^^^ b') (nimMul a' b') hrem
        rw [hre, hBH_add] at heq
        have hB1_pos : 0 < B₁ := F_pos (k + 1)
        have heq_rem : nimMul a' b' = H₁ := by
          have := congrArg (· % B₁) heq
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hc1 a' ha' b' hb')] at this
          have h1 : (B₁ + H₁) % B₁ = H₁ := by
            rw [Nat.add_mod, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (H_lt_F (k + 1)), Nat.mod_eq_of_lt (H_lt_F (k + 1))]
          rw [← this, h1]
        have hdiv' : a' ^^^ b' = 1 := by
          have hq : (B₁ * 1 + H₁) / B₁ = 1 := by
            rw [Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt (H_lt_F (k + 1)), add_zero]
          have hq' := congrArg (· / B₁) heq
          rw [Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt (hc1 a' ha' b' hb'), add_zero,
            show B₁ + H₁ = B₁ * 1 + H₁ by omega, hq] at hq'
          exact hq'.symm
        have hb'_eq : b' = a' ^^^ 1 := by
          rw [← hdiv', ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hb'_eq, nimMul_xor_right, nimMul_one_right] at heq_rem
        exact hnot1 a' ha' heq_rem
      · by_contra hlt
        have hlt' : nimMul B₁ B₁ < B₁ ^^^ H₁ := not_le.mp hlt
        rw [hBH_add] at hlt'
        have hB1_pos : 0 < B₁ := F_pos (k + 1)
        have hH1_lt : H₁ < B₁ := H_lt_F (k + 1)
        have hdiv_lt2 : nimMul B₁ B₁ / B₁ < 2 := (Nat.div_lt_iff_lt_mul hB1_pos).mpr (by omega)
        have hq01 : nimMul B₁ B₁ / B₁ = 0 ∨ nimMul B₁ B₁ / B₁ = 1 := by
          generalize nimMul B₁ B₁ / B₁ = q at hdiv_lt2 ⊢
          omega
        rcases hq01 with hq0 | hq1
        · have hw_lt : nimMul B₁ B₁ < B₁ := by
            have := Nat.div_add_mod (nimMul B₁ B₁) B₁
            have := Nat.mod_lt (nimMul B₁ B₁) hB1_pos
            rw [hq0, mul_zero, zero_add] at *
            omega
          obtain ⟨a', ha', ha_eq⟩ := nimMul_sq_surj_range hc1 _ hw_lt
          have hmem : nimMul B₁ B₁ ∈ excl B₁ B₁ := by
            rw [mem_excl_iff]
            exact ⟨a', ha', a', ha', by rw [nimMul_comm a' B₁, Nat.xor_self, Nat.zero_xor, ha_eq]⟩
          rw [nimMul_eq_mex] at hmem
          exact mex_notMem (excl B₁ B₁) hmem
        · have hw_mod : nimMul B₁ B₁ % B₁ < H₁ := by
            have := (Nat.div_add_mod (nimMul B₁ B₁) B₁).symm
            rw [hq1, mul_one] at this
            omega
          obtain ⟨a', ha', ha_eq⟩ := hltH1 (nimMul B₁ B₁ % B₁) hw_mod
          let b' := a' ^^^ 1
          have hb' : b' < B₁ := by
            have h1 : 1 < B₁ := by
              have := F_eq_two_mul_H (k + 1)
              have := H_pos (k + 1)
              omega
            dsimp [b', B₁, F] at ha' h1 ⊢
            exact xor_lt_two_pow (2 ^ (k + 1)) a' 1 ha' h1
          have hmem : nimMul B₁ B₁ ∈ excl B₁ B₁ := by
            rw [mem_excl_iff]
            refine ⟨a', ha', b', hb', ?_⟩
            have h1 : a' ^^^ b' = 1 := by
              dsimp [b']; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            have hre : nimMul a' B₁ ^^^ nimMul B₁ b' ^^^ nimMul a' b' =
                B₁ * 1 + (nimMul a' a' ^^^ a') := by
              rw [nimMul_comm a' B₁, ← nimMul_xor_right, h1, hm1 1 (by
                have := F_eq_two_mul_H (k + 1); have := H_pos (k + 1); omega)]
              dsimp [b']
              rw [nimMul_xor_right, nimMul_one_right]
              have hrem : nimMul a' a' ^^^ a' < B₁ := by
                dsimp [B₁, F]; exact xor_lt_two_pow (2 ^ (k + 1)) _ _ (hc1 a' ha' a' ha') ha'
              dsimp [B₁, F] at hrem ⊢
              exact pow_two_mul_add_xor (2 ^ (k + 1)) 1 (nimMul a' a' ^^^ a') hrem
            rw [hre, ha_eq, mul_one]
            have := (Nat.div_add_mod (nimMul B₁ B₁) B₁).symm
            rw [hq1, mul_one] at this
            exact this
          rw [nimMul_eq_mex] at hmem
          exact mex_notMem (excl B₁ B₁) hmem
    exact ⟨hc1, hm1, hsq1, hnot1, hltH1⟩

private lemma fermat_mul_lt (k : ℕ) : ∀ a < F k, ∀ b < F k, nimMul a b < F k :=
  (fermat_all k).1

private lemma fermat_mul_left (k : ℕ) : ∀ x < F k, nimMul (F k) x = F k * x :=
  (fermat_all k).2.1

private lemma fermat_sq (k : ℕ) : nimMul (F k) (F k) = F k ^^^ H k :=
  (fermat_all k).2.2.1

/-! ### Part 4: Blanco Gomez's decomposition `T m n = V (m ^^^ n) (m &&& n)` -/

private lemma two_pow_lt_F {e k : ℕ} (he : e < 2 ^ k) : 2 ^ e < F k := by
  dsimp [F]
  exact Nat.pow_lt_pow_right (by omega) he

private lemma pow_add_nimMul_bound (k : ℕ) :
    ∀ a < 2 ^ k, ∀ b < 2 ^ k, a &&& b = 0 → nimMul (2 ^ a) (2 ^ b) = 2 ^ (a + b) := by
  induction k with
  | zero =>
    intro a ha b hb _
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst a b
    exact nimMul_one_left 1
  | succ k ih =>
    intro a ha b hb hab
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    let qa := a / 2 ^ k; let ra := a % 2 ^ k
    let qb := b / 2 ^ k; let rb := b % 2 ^ k
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have hra : ra < 2 ^ k := Nat.mod_lt _ hp
    have hrb : rb < 2 ^ k := Nat.mod_lt _ hp
    have hqa : qa < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm, ← hpow]; exact ha)
    have hqb : qb < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm, ← hpow]; exact hb)
    have ha_eq : a = 2 ^ k * qa + ra := (Nat.div_add_mod a (2 ^ k)).symm
    have hb_eq : b = 2 ^ k * qb + rb := (Nat.div_add_mod b (2 ^ k)).symm
    have hab_r : ra &&& rb = 0 := by
      have htb := congrArg (fun t => t.testBit) hab
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < k
      · have hta : a.testBit i = ra.testBit i := by
          rw [ha_eq, ← pow_two_mul_add_xor k qa ra hra, Nat.testBit_xor]
          have : (2 ^ k * qa).testBit i = false := by
            rw [mul_comm, Nat.testBit_mul_two_pow]
            simp [Nat.not_le_of_gt hi]
          simp [this]
        have htb' : b.testBit i = rb.testBit i := by
          rw [hb_eq, ← pow_two_mul_add_xor k qb rb hrb, Nat.testBit_xor]
          have : (2 ^ k * qb).testBit i = false := by
            rw [mul_comm, Nat.testBit_mul_two_pow]
            simp [Nat.not_le_of_gt hi]
          simp [this]
        rw [← hta, ← htb']
        have := congrArg (fun t => t.testBit i) hab
        simpa [Nat.testBit_and] using this
      · have h1 : ra.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hra (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h1]
    have hnot11 : ¬(qa = 1 ∧ qb = 1) := by
      rintro ⟨hqa1, hqb1⟩
      have hta : a.testBit k = true := by
        rw [ha_eq, hqa1, ← pow_two_mul_add_xor k 1 ra hra, mul_one]
        simp [Nat.testBit_xor, Nat.testBit_lt_two_pow hra]
      have htb' : b.testBit k = true := by
        rw [hb_eq, hqb1, ← pow_two_mul_add_xor k 1 rb hrb, mul_one]
        simp [Nat.testBit_xor, Nat.testBit_lt_two_pow hrb]
      have := congrArg (fun t => t.testBit k) hab
      simp [Nat.testBit_and, hta, htb'] at this
    have hrab_lt : ra + rb < 2 ^ k := by
      rw [add_eq_xor_add_two_and ra rb, hab_r, mul_zero, add_zero]
      exact xor_lt_two_pow k ra rb hra hrb
    have hqa01 : qa = 0 ∨ qa = 1 := by generalize qa = q at hqa ⊢; omega
    have hqb01 : qb = 0 ∨ qb = 1 := by generalize qb = q at hqb ⊢; omega
    rcases hqa01 with hqa0 | hqa1 <;>
      rcases hqb01 with hqb0 | hqb1
    · have ha' : a = ra := by rw [ha_eq, hqa0, mul_zero, zero_add]
      have hb' : b = rb := by rw [hb_eq, hqb0, mul_zero, zero_add]
      rw [ha', hb']
      exact ih ra hra rb hrb hab_r
    · have ha' : a = ra := by rw [ha_eq, hqa0, mul_zero, zero_add]
      have hb' : b = 2 ^ k + rb := by rw [hb_eq, hqb1, mul_one]
      rw [ha', hb', pow_add]
      have hbF : 2 ^ rb < F k := two_pow_lt_F hrb
      have habF : 2 ^ (ra + rb) < F k := two_pow_lt_F hrab_lt
      change nimMul (2 ^ ra) (F k * 2 ^ rb) = _
      rw [← fermat_mul_left k (2 ^ rb) hbF, ← nimMul_assoc,
        nimMul_comm (2 ^ ra) (F k), nimMul_assoc,
        ih ra hra rb hrb hab_r, fermat_mul_left k _ habF]
      dsimp [F]; rw [← pow_add, add_left_comm]
    · have ha' : a = 2 ^ k + ra := by rw [ha_eq, hqa1, mul_one]
      have hb' : b = rb := by rw [hb_eq, hqb0, mul_zero, zero_add]
      rw [ha', hb', pow_add]
      have haF : 2 ^ ra < F k := two_pow_lt_F hra
      have habF : 2 ^ (ra + rb) < F k := two_pow_lt_F hrab_lt
      change nimMul (F k * 2 ^ ra) (2 ^ rb) = _
      rw [← fermat_mul_left k (2 ^ ra) haF, nimMul_assoc,
        ih ra hra rb hrb hab_r, fermat_mul_left k _ habF]
      dsimp [F]; rw [← pow_add, add_assoc]
    · exact False.elim (hnot11 ⟨hqa1, hqb1⟩)

private lemma pow_add_nimMul {a b : ℕ} (hab : a &&& b = 0) :
    nimMul (2 ^ a) (2 ^ b) = 2 ^ (a + b) := by
  let k := a + b + 1
  have ha : a < 2 ^ k := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self.le)
  have hb : b < 2 ^ k := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self.le)
  exact pow_add_nimMul_bound k a ha b hb hab

private noncomputable def V (X D : ℕ) : ℕ :=
  nimMul (2 ^ X) (nimMul (2 ^ D) (2 ^ D))

private lemma V_pos (X D : ℕ) : 0 < V X D :=
  nimMul_pos (Nat.two_pow_pos X) (nimMul_pos (Nat.two_pow_pos D) (Nat.two_pow_pos D))

private lemma T_eq_V (m n : ℕ) : T m n = V (m ^^^ n) (m &&& n) := by
  let A := m &&& n
  let M := m ^^^ A
  let N := n ^^^ A
  have hMA : M &&& A = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [M, A, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases m.testBit i <;> cases n.testBit i <;> rfl
  have hNA : N &&& A = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [N, A, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases m.testBit i <;> cases n.testBit i <;> rfl
  have hMN : M &&& N = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [M, N, A, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases m.testBit i <;> cases n.testBit i <;> rfl
  have hm_eq : M + A = m := by
    rw [add_eq_xor_add_two_and M A, hMA, mul_zero, add_zero]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [M, A, Nat.testBit_xor, Nat.testBit_and]
    cases m.testBit i <;> cases n.testBit i <;> rfl
  have hn_eq : N + A = n := by
    rw [add_eq_xor_add_two_and N A, hNA, mul_zero, add_zero]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [N, A, Nat.testBit_xor, Nat.testBit_and]
    cases m.testBit i <;> cases n.testBit i <;> rfl
  have hX_eq : M + N = m ^^^ n := by
    rw [add_eq_xor_add_two_and M N, hMN, mul_zero, add_zero]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [M, N, A, Nat.testBit_xor, Nat.testBit_and]
    cases m.testBit i <;> cases n.testBit i <;> rfl
  dsimp [T, V]
  conv_lhs => rw [← hm_eq, ← hn_eq, ← pow_add_nimMul hMA, ← pow_add_nimMul hNA]
  have hre : nimMul (nimMul (2 ^ M) (2 ^ A)) (nimMul (2 ^ N) (2 ^ A)) =
      nimMul (nimMul (2 ^ M) (2 ^ N)) (nimMul (2 ^ A) (2 ^ A)) := by
    have h1 : nimMul (nimMul (2 ^ M) (2 ^ A)) (nimMul (2 ^ N) (2 ^ A)) =
        nimMul (2 ^ M) (nimMul (2 ^ A) (nimMul (2 ^ N) (2 ^ A))) := nimMul_assoc _ _ _
    have h2 : nimMul (2 ^ A) (nimMul (2 ^ N) (2 ^ A)) =
        nimMul (2 ^ N) (nimMul (2 ^ A) (2 ^ A)) := by
      rw [← nimMul_assoc, nimMul_comm (2 ^ A) (2 ^ N), nimMul_assoc]
    rw [h1, h2, ← nimMul_assoc]
  rw [hre, pow_add_nimMul hMN, hX_eq]

private lemma V_lt_F (k X D : ℕ) (hX : X < 2 ^ k) (hD : D < 2 ^ k) : V X D < F k := by
  dsimp [V]
  exact fermat_mul_lt k _ (two_pow_lt_F hX) _ (fermat_mul_lt k _ (two_pow_lt_F hD) _ (two_pow_lt_F hD))

private lemma V_inj_aux (k : ℕ) :
    ∀ X D X' D' : ℕ, X < 2 ^ k → D < 2 ^ k → X' < 2 ^ k → D' < 2 ^ k →
      X &&& D = 0 → X' &&& D' = 0 → V X D = V X' D' → X = X' ∧ D = D' := by
  induction k with
  | zero =>
    intro X D X' D' hX hD hX' hD' _ _ _
    omega
  | succ k ih =>
    intro X D X' D' hX hD hX' hD' hXD hXD' heq
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    have split_case : ∀ x d : ℕ, x < 2 ^ (k + 1) → d < 2 ^ (k + 1) → x &&& d = 0 →
        (x / 2 ^ k = 0 ∧ d / 2 ^ k = 0 ∧ V x d = V (x % 2 ^ k) (d % 2 ^ k)) ∨
        (x / 2 ^ k = 1 ∧ d / 2 ^ k = 0 ∧
          V x d = F k * V (x % 2 ^ k) (d % 2 ^ k)) ∨
        (x / 2 ^ k = 0 ∧ d / 2 ^ k = 1 ∧
          V x d = F k * V (x % 2 ^ k) (d % 2 ^ k) +
            nimMul (H k) (V (x % 2 ^ k) (d % 2 ^ k))) := by
      intro x d hx hd hxd
      let qx := x / 2 ^ k; let rx := x % 2 ^ k
      let qd := d / 2 ^ k; let rd := d % 2 ^ k
      have hrx : rx < 2 ^ k := Nat.mod_lt _ hp
      have hrd : rd < 2 ^ k := Nat.mod_lt _ hp
      have hqx : qx < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm, ← hpow]; exact hx)
      have hqd : qd < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm, ← hpow]; exact hd)
      have hx_eq : x = 2 ^ k * qx + rx := (Nat.div_add_mod x (2 ^ k)).symm
      have hd_eq : d = 2 ^ k * qd + rd := (Nat.div_add_mod d (2 ^ k)).symm
      have hnot11 : ¬(qx = 1 ∧ qd = 1) := by
        rintro ⟨hqx1, hqd1⟩
        have htx : x.testBit k = true := by
          rw [hx_eq, hqx1, ← pow_two_mul_add_xor k 1 rx hrx, mul_one]
          simp [Nat.testBit_xor, Nat.testBit_lt_two_pow hrx]
        have htd : d.testBit k = true := by
          rw [hd_eq, hqd1, ← pow_two_mul_add_xor k 1 rd hrd, mul_one]
          simp [Nat.testBit_xor, Nat.testBit_lt_two_pow hrd]
        have := congrArg (fun t => t.testBit k) hxd
        simp [Nat.testBit_and, htx, htd] at this
      have hqx01 : qx = 0 ∨ qx = 1 := by generalize qx = q at hqx ⊢; omega
      have hqd01 : qd = 0 ∨ qd = 1 := by generalize qd = q at hqd ⊢; omega
      rcases hqx01 with hqx0 | hqx1 <;>
        rcases hqd01 with hqd0 | hqd1
      · left
        have hx' : x = rx := by rw [hx_eq, hqx0, mul_zero, zero_add]
        have hd' : d = rd := by rw [hd_eq, hqd0, mul_zero, zero_add]
        refine ⟨hqx0, hqd0, ?_⟩
        conv_lhs => rw [hx', hd']
      · right; right
        have hx' : x = rx := by rw [hx_eq, hqx0, mul_zero, zero_add]
        have hd' : d = 2 ^ k + rd := by rw [hd_eq, hqd1, mul_one]
        refine ⟨hqx0, hqd1, ?_⟩
        dsimp [V]
        conv_lhs => rw [hx', hd', pow_add]
        change nimMul (2 ^ rx) (nimMul (F k * 2 ^ rd) (F k * 2 ^ rd)) = _
        rw [← fermat_mul_left k (2 ^ rd) (two_pow_lt_F hrd)]
        have hdd : nimMul (nimMul (F k) (2 ^ rd)) (nimMul (F k) (2 ^ rd)) =
            nimMul (nimMul (F k) (F k)) (nimMul (2 ^ rd) (2 ^ rd)) := by
          have h1 : nimMul (nimMul (F k) (2 ^ rd)) (nimMul (F k) (2 ^ rd)) =
              nimMul (F k) (nimMul (2 ^ rd) (nimMul (F k) (2 ^ rd))) := nimMul_assoc _ _ _
          have h2 : nimMul (2 ^ rd) (nimMul (F k) (2 ^ rd)) =
              nimMul (F k) (nimMul (2 ^ rd) (2 ^ rd)) := by
            rw [← nimMul_assoc, nimMul_comm (2 ^ rd) (F k), nimMul_assoc]
          rw [h1, h2, ← nimMul_assoc]
        rw [hdd, fermat_sq k, nimMul_xor_left, nimMul_xor_right,
          ← nimMul_assoc (2 ^ rx) (F k), nimMul_comm (2 ^ rx) (F k), nimMul_assoc,
          ← nimMul_assoc (2 ^ rx) (H k), nimMul_comm (2 ^ rx) (H k), nimMul_assoc]
        have hV_lt : V rx rd < F k := V_lt_F k rx rd hrx hrd
        have hV_eq : nimMul (2 ^ rx) (nimMul (2 ^ rd) (2 ^ rd)) = V rx rd := rfl
        rw [hV_eq, fermat_mul_left k (V rx rd) hV_lt]
        have hHV_lt : nimMul (H k) (V rx rd) < F k := fermat_mul_lt k _ (H_lt_F k) _ hV_lt
        dsimp [F] at hHV_lt ⊢
        exact pow_two_mul_add_xor (2 ^ k) (V rx rd) (nimMul (H k) (V rx rd)) hHV_lt
      · right; left
        have hx' : x = 2 ^ k + rx := by rw [hx_eq, hqx1, mul_one]
        have hd' : d = rd := by rw [hd_eq, hqd0, mul_zero, zero_add]
        refine ⟨hqx1, hqd0, ?_⟩
        dsimp [V]
        conv_lhs => rw [hx', hd', pow_add]
        change nimMul (F k * 2 ^ rx) (nimMul (2 ^ rd) (2 ^ rd)) = _
        rw [← fermat_mul_left k (2 ^ rx) (two_pow_lt_F hrx), nimMul_assoc]
        have hV_eq : nimMul (2 ^ rx) (nimMul (2 ^ rd) (2 ^ rd)) = V rx rd := rfl
        rw [hV_eq, fermat_mul_left k (V rx rd) (V_lt_F k rx rd hrx hrd)]
      · exact False.elim (hnot11 ⟨hqx1, hqd1⟩)
    have hrxd : (X % 2 ^ k) &&& (D % 2 ^ k) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < k
      · have h1 : (X % 2 ^ k).testBit i = X.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        have h2 : (D % 2 ^ k).testBit i = D.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        rw [h1, h2]
        have := congrArg (fun t => t.testBit i) hXD
        simpa [Nat.testBit_and] using this
      · have h1 : (X % 2 ^ k).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ hp) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h1]
    have hrxd' : (X' % 2 ^ k) &&& (D' % 2 ^ k) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < k
      · have h1 : (X' % 2 ^ k).testBit i = X'.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        have h2 : (D' % 2 ^ k).testBit i = D'.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        rw [h1, h2]
        have := congrArg (fun t => t.testBit i) hXD'
        simpa [Nat.testBit_and] using this
      · have h1 : (X' % 2 ^ k).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ hp) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h1]
    have hV0_lt := V_lt_F k (X % 2 ^ k) (D % 2 ^ k) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    have hV0'_lt := V_lt_F k (X' % 2 ^ k) (D' % 2 ^ k) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    have hV0_pos := V_pos (X % 2 ^ k) (D % 2 ^ k)
    have hV0'_pos := V_pos (X' % 2 ^ k) (D' % 2 ^ k)
    have hHV_lt := fermat_mul_lt k _ (H_lt_F k) _ hV0_lt
    have hHV'_lt := fermat_mul_lt k _ (H_lt_F k) _ hV0'_lt
    have hHV_pos := nimMul_pos (H_pos k) hV0_pos
    have hHV'_pos := nimMul_pos (H_pos k) hV0'_pos
    have hF_pos := F_pos k
    have hc1 := split_case X D hX hD hXD
    have hc2 := split_case X' D' hX' hD' hXD'
    have hsub : X % 2 ^ k = X' % 2 ^ k ∧ D % 2 ^ k = D' % 2 ^ k ∧
        X / 2 ^ k = X' / 2 ^ k ∧ D / 2 ^ k = D' / 2 ^ k := by
      rcases hc1 with ⟨hx0, hd0, hv1⟩ | ⟨hx1, hd0, hv1⟩ | ⟨hx0, hd1, hv1⟩ <;>
        rcases hc2 with ⟨hx'0, hd'0, hv2⟩ | ⟨hx'1, hd'0, hv2⟩ | ⟨hx'0, hd'1, hv2⟩
      · rw [hv1, hv2] at heq
        have ⟨hxm, hdm⟩ := ih _ _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
          (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hrxd hrxd' heq
        exact ⟨hxm, hdm, hx0.trans hx'0.symm, hd0.trans hd'0.symm⟩
      · rw [hv1, hv2] at heq
        have : F k * 1 ≤ F k * V (X' % 2 ^ k) (D' % 2 ^ k) :=
          Nat.mul_le_mul_left (F k) hV0'_pos
        omega
      · rw [hv1, hv2] at heq
        have : F k * 1 ≤ F k * V (X' % 2 ^ k) (D' % 2 ^ k) :=
          Nat.mul_le_mul_left (F k) hV0'_pos
        omega
      · rw [hv1, hv2] at heq
        have : F k * 1 ≤ F k * V (X % 2 ^ k) (D % 2 ^ k) :=
          Nat.mul_le_mul_left (F k) hV0_pos
        omega
      · rw [hv1, hv2] at heq
        have hVeq : V (X % 2 ^ k) (D % 2 ^ k) = V (X' % 2 ^ k) (D' % 2 ^ k) :=
          Nat.eq_of_mul_eq_mul_left hF_pos heq
        have ⟨hxm, hdm⟩ := ih _ _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
          (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hrxd hrxd' hVeq
        exact ⟨hxm, hdm, hx1.trans hx'1.symm, hd0.trans hd'0.symm⟩
      · rw [hv1, hv2] at heq
        have hmod := congrArg (· % F k) heq
        rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hHV'_lt] at hmod
        omega
      · rw [hv1, hv2] at heq
        have : F k * 1 ≤ F k * V (X % 2 ^ k) (D % 2 ^ k) :=
          Nat.mul_le_mul_left (F k) hV0_pos
        omega
      · rw [hv1, hv2] at heq
        have hmod := congrArg (· % F k) heq
        rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hHV_lt] at hmod
        omega
      · rw [hv1, hv2] at heq
        have hdiv := congrArg (· / F k) heq
        rw [Nat.mul_add_div hF_pos, Nat.div_eq_of_lt hHV_lt, add_zero,
          Nat.mul_add_div hF_pos, Nat.div_eq_of_lt hHV'_lt, add_zero] at hdiv
        have ⟨hxm, hdm⟩ := ih _ _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
          (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hrxd hrxd' hdiv
        exact ⟨hxm, hdm, hx0.trans hx'0.symm, hd1.trans hd'1.symm⟩
    constructor
    · rw [← Nat.div_add_mod X (2 ^ k), ← Nat.div_add_mod X' (2 ^ k), hsub.2.2.1, hsub.1]
    · rw [← Nat.div_add_mod D (2 ^ k), ← Nat.div_add_mod D' (2 ^ k), hsub.2.2.2, hsub.2.1]

private lemma V_inj {X D X' D' : ℕ} (hXD : X &&& D = 0) (hXD' : X' &&& D' = 0)
    (heq : V X D = V X' D') : X = X' ∧ D = D' := by
  let k := X + D + X' + D' + 1
  exact V_inj_aux k X D X' D'
    (lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le)
    (lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le)
    (lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le)
    (lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le)
    hXD hXD' heq

/-! ### Part 5: Counting fibers (`2 ^ bitCount`) and hyperbinary decompositions (`fusc`) -/

private lemma bitCount_step (n : ℕ) : bitCount n = n % 2 + bitCount (n / 2) := by
  cases n with
  | zero => simp [bitCount]
  | succ m => simp [bitCount]

private lemma fusc_even (k : ℕ) : fusc (2 * k) = fusc k := by
  cases k with
  | zero => simp [fusc]
  | succ m =>
    have h2 : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [h2, fusc]
    have hmod : (2 * m + 2) % 2 = 0 := by omega
    simp [hmod]

private lemma fusc_odd (k : ℕ) : fusc (2 * k + 1) = fusc k + fusc (k + 1) := by
  cases k with
  | zero => simp [fusc]
  | succ m =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2, fusc]
    have hmod : (2 * m + 1 + 2) % 2 = 1 := by omega
    simp [hmod]
    have h1 : (2 * m + 1) / 2 = m := by omega
    rw [h1]

private noncomputable def fiberSet (X D : ℕ) : Finset ℕ :=
  (Finset.range (X + 2 * D + 1)).filter fun m =>
    m ^^^ (X + 2 * D - m) = X ∧ m &&& (X + 2 * D - m) = D

private lemma mod_two_of_xor0_and0 {m n : ℕ} (hx : (m ^^^ n) % 2 = 0) (hd : (m &&& n) % 2 = 0) :
    m % 2 = 0 := by
  have hx' := xor_mod_two m n
  have hd' := and_mod_two m n
  rw [hx] at hx'; rw [hd] at hd'
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one n with h0' | h1'
  · exact h0
  · simp [h0, h1'] at hx'
  · simp [h1, h0'] at hx'
  · simp [h1, h1'] at hd'

private lemma mod_two_of_xor0_and1 {m n : ℕ} (_hx : (m ^^^ n) % 2 = 0) (hd : (m &&& n) % 2 = 1) :
    m % 2 = 1 := by
  have hd' := and_mod_two m n
  rw [hd] at hd'
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one n with h0' | h1'
  · simp [h0, h0'] at hd'
  · simp [h0, h1'] at hd'
  · exact h1
  · exact h1

private lemma fiberSet_card (X D : ℕ) (hXD : X &&& D = 0) :
    (fiberSet X D).card = 2 ^ bitCount X := by
  induction hN : X + 2 * D using Nat.strong_induction_on generalizing X D with
  | h N ih =>
    subst hN
    by_cases h0 : X = 0 ∧ D = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have heq : fiberSet 0 0 = {0} := by
        ext m
        simp only [fiberSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; omega
        · rintro rfl; simp
      rw [heq, Finset.card_singleton, bitCount, pow_zero]
    · have hN_pos : 0 < X + 2 * D := by omega
      let X' := X / 2; let D' := D / 2
      have hXD' : X' &&& D' = 0 := by rw [← and_div_two, hXD]
      have hsub_lt : X' + 2 * D' < X + 2 * D := by omega
      have ih_rec := ih (X' + 2 * D') hsub_lt X' D' hXD' rfl
      have hnot11 : ¬(X % 2 = 1 ∧ D % 2 = 1) := by
        rintro ⟨hx1, hd1⟩
        have := and_mod_two X D
        rw [hXD, hx1, hd1] at this
        simp at this
      rcases Nat.mod_two_eq_zero_or_one X with hx0 | hx1 <;>
        rcases Nat.mod_two_eq_zero_or_one D with hd0 | hd1
      · have hbi : (fiberSet X D).card = (fiberSet X' D').card := by
          refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
          · intro m hm
            simp only [fiberSet, Finset.mem_filter, Finset.mem_range] at hm ⊢
            rcases hm with ⟨hmN, hmx, hmd⟩
            have hm_even : m % 2 = 0 :=
              mod_two_of_xor0_and0 (hmx.symm ▸ hx0) (hmd.symm ▸ hd0)
            have hn_div : (X + 2 * D - m) / 2 = X' + 2 * D' - m / 2 := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [← hn_div, ← xor_div_two, hmx]
            · rw [← hn_div, ← and_div_two, hmd]
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [fiberSet, Finset.mem_filter] at hm₁ hm₂
            have hm1_even : m₁ % 2 = 0 :=
              mod_two_of_xor0_and0 (hm₁.2.1.symm ▸ hx0) (hm₁.2.2.symm ▸ hd0)
            have hm2_even : m₂ % 2 = 0 :=
              mod_two_of_xor0_and0 (hm₂.2.1.symm ▸ hx0) (hm₂.2.2.symm ▸ hd0)
            omega
          · intro m' hm'
            simp only [fiberSet, Finset.mem_filter, Finset.mem_range] at hm' ⊢
            refine ⟨2 * m', ⟨by omega, ?_, ?_⟩, by omega⟩
            · have hsub : X + 2 * D - 2 * m' = 2 * (X' + 2 * D' - m') := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [xor_div_two]; simp [hm'.2.1]; rfl
              · rw [xor_mod_two]; simp [hx0]
            · have hsub : X + 2 * D - 2 * m' = 2 * (X' + 2 * D' - m') := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [and_div_two]; simp [hm'.2.2]; rfl
              · rw [and_mod_two]; simp [hd0]
        rw [hbi, ih_rec, bitCount_step X, hx0, zero_add]
      · have hbi : (fiberSet X D).card = (fiberSet X' D').card := by
          refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
          · intro m hm
            simp only [fiberSet, Finset.mem_filter, Finset.mem_range] at hm ⊢
            rcases hm with ⟨hmN, hmx, hmd⟩
            have hm_odd : m % 2 = 1 :=
              mod_two_of_xor0_and1 (hmx.symm ▸ hx0) (hmd.symm ▸ hd1)
            have hn_div : (X + 2 * D - m) / 2 = X' + 2 * D' - m / 2 := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [← hn_div, ← xor_div_two, hmx]
            · rw [← hn_div, ← and_div_two, hmd]
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [fiberSet, Finset.mem_filter] at hm₁ hm₂
            have hm1_odd : m₁ % 2 = 1 :=
              mod_two_of_xor0_and1 (hm₁.2.1.symm ▸ hx0) (hm₁.2.2.symm ▸ hd1)
            have hm2_odd : m₂ % 2 = 1 :=
              mod_two_of_xor0_and1 (hm₂.2.1.symm ▸ hx0) (hm₂.2.2.symm ▸ hd1)
            omega
          · intro m' hm'
            simp only [fiberSet, Finset.mem_filter, Finset.mem_range] at hm' ⊢
            refine ⟨2 * m' + 1, ⟨by omega, ?_, ?_⟩, by omega⟩
            · have hsub : X + 2 * D - (2 * m' + 1) = 2 * (X' + 2 * D' - m') + 1 := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [xor_div_two]
                have hd1' : (2 * m' + 1) / 2 = m' := by omega
                have hd2' : (2 * (X' + 2 * D' - m') + 1) / 2 = X' + 2 * D' - m' := by omega
                rw [hd1', hd2', hm'.2.1]
              · rw [xor_mod_two]; simp [hx0]
            · have hsub : X + 2 * D - (2 * m' + 1) = 2 * (X' + 2 * D' - m') + 1 := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [and_div_two]
                have hd1' : (2 * m' + 1) / 2 = m' := by omega
                have hd2' : (2 * (X' + 2 * D' - m') + 1) / 2 = X' + 2 * D' - m' := by omega
                rw [hd1', hd2', hm'.2.2]
              · rw [and_mod_two]; simp [hd1]
        rw [hbi, ih_rec, bitCount_step X, hx0, zero_add]
      · let S0 := (fiberSet X D).filter fun m => m % 2 = 0
        let S1 := (fiberSet X D).filter fun m => m % 2 = 1
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro m h0' h1'
          simp only [S0, S1, Finset.mem_filter] at h0' h1'
          omega
        have hunion : S0 ∪ S1 = fiberSet X D := by
          ext m
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          rcases Nat.mod_two_eq_zero_or_one m with h0' | h1'
          · simp [h0']
          · simp [h1']
        have hS0 : S0.card = (fiberSet X' D').card := by
          refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
          · intro m hm
            simp only [S0, fiberSet, Finset.mem_filter, Finset.mem_range] at hm ⊢
            rcases hm with ⟨⟨hmN, hmx, hmd⟩, hm0⟩
            have hn_div : (X + 2 * D - m) / 2 = X' + 2 * D' - m / 2 := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [← hn_div, ← xor_div_two, hmx]
            · rw [← hn_div, ← and_div_two, hmd]
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [S0, Finset.mem_filter] at hm₁ hm₂
            omega
          · intro m' hm'
            simp only [S0, fiberSet, Finset.mem_filter, Finset.mem_range] at hm' ⊢
            refine ⟨2 * m', ⟨⟨by omega, ?_, ?_⟩, by omega⟩, by omega⟩
            · have hsub : X + 2 * D - 2 * m' = 2 * (X' + 2 * D' - m') + 1 := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [xor_div_two]
                have hd1' : (2 * m') / 2 = m' := by omega
                have hd2' : (2 * (X' + 2 * D' - m') + 1) / 2 = X' + 2 * D' - m' := by omega
                rw [hd1', hd2', hm'.2.1]
              · rw [xor_mod_two]; simp [hx1]
            · have hsub : X + 2 * D - 2 * m' = 2 * (X' + 2 * D' - m') + 1 := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [and_div_two]
                have hd1' : (2 * m') / 2 = m' := by omega
                have hd2' : (2 * (X' + 2 * D' - m') + 1) / 2 = X' + 2 * D' - m' := by omega
                rw [hd1', hd2', hm'.2.2]
              · rw [and_mod_two]; simp [hd0]
        have hS1 : S1.card = (fiberSet X' D').card := by
          refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
          · intro m hm
            simp only [S1, fiberSet, Finset.mem_filter, Finset.mem_range] at hm ⊢
            rcases hm with ⟨⟨hmN, hmx, hmd⟩, hm1⟩
            have hn_div : (X + 2 * D - m) / 2 = X' + 2 * D' - m / 2 := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [← hn_div, ← xor_div_two, hmx]
            · rw [← hn_div, ← and_div_two, hmd]
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [S1, Finset.mem_filter] at hm₁ hm₂
            omega
          · intro m' hm'
            simp only [S1, fiberSet, Finset.mem_filter, Finset.mem_range] at hm' ⊢
            refine ⟨2 * m' + 1, ⟨⟨by omega, ?_, ?_⟩, by omega⟩, by omega⟩
            · have hsub : X + 2 * D - (2 * m' + 1) = 2 * (X' + 2 * D' - m') := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [xor_div_two]
                have hd1' : (2 * m' + 1) / 2 = m' := by omega
                have hd2' : (2 * (X' + 2 * D' - m')) / 2 = X' + 2 * D' - m' := by omega
                rw [hd1', hd2', hm'.2.1]
              · rw [xor_mod_two]; simp [hx1]
            · have hsub : X + 2 * D - (2 * m' + 1) = 2 * (X' + 2 * D' - m') := by omega
              rw [hsub]
              apply eq_of_div_mod_two
              · rw [and_div_two]
                have hd1' : (2 * m' + 1) / 2 = m' := by omega
                have hd2' : (2 * (X' + 2 * D' - m')) / 2 = X' + 2 * D' - m' := by omega
                rw [hd1', hd2', hm'.2.2]
              · rw [and_mod_two]; simp [hd0]
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hS0, hS1, ih_rec,
          bitCount_step X, hx1, add_comm 1, pow_succ']
        dsimp [X']; rw [← two_mul]
      · exact False.elim (hnot11 ⟨hx1, hd1⟩)

private noncomputable def H_set (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter fun p =>
    p.1 + 2 * p.2 = N ∧ p.1 &&& p.2 = 0

private lemma H_set_card (N : ℕ) : (H_set N).card = fusc (N + 1) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero =>
      have heq : H_set 0 = {(0, 0)} := by
        ext p
        rcases p with ⟨a, b⟩
        simp only [H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.ext_iff]
        constructor
        · intro h
          have : a = 0 := by omega
          have : b = 0 := by omega
          exact ⟨‹a = 0›, ‹b = 0›⟩
        · rintro ⟨rfl, rfl⟩; simp
      rw [heq, Finset.card_singleton, zero_add, fusc]
    | succ M =>
      rcases Nat.mod_two_eq_zero_or_one (M + 1) with h0 | h1
      · let k := (M + 1) / 2 - 1
        have hM1 : M + 1 = 2 * k + 2 := by omega
        let E0 := (H_set (M + 1)).filter fun p => p.2 % 2 = 0
        let E1 := (H_set (M + 1)).filter fun p => p.2 % 2 = 1
        have hdisj : Disjoint E0 E1 := by
          rw [Finset.disjoint_left]
          intro p hp0 hp1
          simp only [E0, E1, Finset.mem_filter] at hp0 hp1
          omega
        have hunion : E0 ∪ E1 = H_set (M + 1) := by
          ext p
          simp only [E0, E1, Finset.mem_union, Finset.mem_filter]
          rcases Nat.mod_two_eq_zero_or_one p.2 with h20 | h21
          · simp [h20]
          · simp [h21]
        have hE0 : E0.card = (H_set (k + 1)).card := by
          refine Finset.card_bij (fun p _ => (p.1 / 2, p.2 / 2)) ?_ ?_ ?_
          · intro p hp
            simp only [E0, H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            rcases hp with ⟨⟨⟨hp1, hp2⟩, hsum, hand⟩, hp20⟩
            refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
            rw [← and_div_two, hand]
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [E0, H_set, Finset.mem_filter] at hp₁ hp₂
            have h1_even : p₁.1 % 2 = 0 := by omega
            have h2_even : p₂.1 % 2 = 0 := by omega
            have hfst := congrArg Prod.fst heq
            have hsnd := congrArg Prod.snd heq
            dsimp at hfst hsnd
            ext <;> omega
          · intro q hq
            simp only [E0, H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
            refine ⟨(2 * q.1, 2 * q.2), ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩,
              by ext <;> dsimp <;> omega⟩
            apply eq_of_div_mod_two
            · rw [and_div_two]
              have hd1 : (2 * q.1) / 2 = q.1 := by omega
              have hd2 : (2 * q.2) / 2 = q.2 := by omega
              rw [hd1, hd2, hq.2.2]
            · rw [and_mod_two]; simp
        have hE1 : E1.card = (H_set k).card := by
          refine Finset.card_bij (fun p _ => (p.1 / 2, p.2 / 2)) ?_ ?_ ?_
          · intro p hp
            simp only [E1, H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            rcases hp with ⟨⟨⟨hp1, hp2⟩, hsum, hand⟩, hp21⟩
            refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
            rw [← and_div_two, hand]
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [E1, H_set, Finset.mem_filter] at hp₁ hp₂
            have h1_even : p₁.1 % 2 = 0 := by omega
            have h2_even : p₂.1 % 2 = 0 := by omega
            have hfst := congrArg Prod.fst heq
            have hsnd := congrArg Prod.snd heq
            dsimp at hfst hsnd
            ext <;> omega
          · intro q hq
            simp only [E1, H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
            refine ⟨(2 * q.1, 2 * q.2 + 1), ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩,
              by ext <;> dsimp <;> omega⟩
            apply eq_of_div_mod_two
            · rw [and_div_two]
              have hd1 : (2 * q.1) / 2 = q.1 := by omega
              have hd2 : (2 * q.2 + 1) / 2 = q.2 := by omega
              rw [hd1, hd2, hq.2.2]
            · rw [and_mod_two]; simp
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hE0, hE1,
          ih (k + 1) (by omega), ih k (by omega), show (M + 1) + 1 = 2 * (k + 1) + 1 by omega,
          fusc_odd (k + 1), add_comm (fusc (k + 2))]
      · let k := M / 2
        have hM1 : M + 1 = 2 * k + 1 := by omega
        have hbij : (H_set (M + 1)).card = (H_set k).card := by
          refine Finset.card_bij (fun p _ => (p.1 / 2, p.2 / 2)) ?_ ?_ ?_
          · intro p hp
            simp only [H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            rcases hp with ⟨⟨hp1, hp2⟩, hsum, hand⟩
            have hp1_odd : p.1 % 2 = 1 := by omega
            have hp2_even : p.2 % 2 = 0 := by
              have := and_mod_two p.1 p.2
              rw [hand, hp1_odd] at this
              rcases Nat.mod_two_eq_zero_or_one p.2 with h20 | h21
              · exact h20
              · simp [h21] at this
            refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
            rw [← and_div_two, hand]
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [H_set, Finset.mem_filter] at hp₁ hp₂
            have h11 : p₁.1 % 2 = 1 := by omega
            have h21 : p₂.1 % 2 = 1 := by omega
            have h12 : p₁.2 % 2 = 0 := by
              have := and_mod_two p₁.1 p₁.2
              rw [hp₁.2.2, h11] at this
              rcases Nat.mod_two_eq_zero_or_one p₁.2 with h20 | h21'
              · exact h20
              · simp [h21'] at this
            have h22 : p₂.2 % 2 = 0 := by
              have := and_mod_two p₂.1 p₂.2
              rw [hp₂.2.2, h21] at this
              rcases Nat.mod_two_eq_zero_or_one p₂.2 with h20 | h21'
              · exact h20
              · simp [h21'] at this
            have hfst := congrArg Prod.fst heq
            have hsnd := congrArg Prod.snd heq
            dsimp at hfst hsnd
            ext <;> omega
          · intro q hq
            simp only [H_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
            refine ⟨(2 * q.1 + 1, 2 * q.2), ⟨⟨by omega, by omega⟩, by omega, ?_⟩,
              by ext <;> dsimp <;> omega⟩
            apply eq_of_div_mod_two
            · rw [and_div_two]
              have hd1 : (2 * q.1 + 1) / 2 = q.1 := by omega
              have hd2 : (2 * q.2) / 2 = q.2 := by omega
              rw [hd1, hd2, hq.2.2]
            · rw [and_mod_two]; simp
        rw [hbij, ih k (by omega), show (M + 1) + 1 = 2 * (k + 1) by omega, fusc_even]

private lemma xor_and_disjoint (m n : ℕ) : (m ^^^ n) &&& (m &&& n) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases m.testBit i <;> cases n.testBit i <;> rfl

private lemma proof_main :
    ∀ N : ℕ,
      ((Finset.range (N + 1)).image fun m => T m (N - m)).card = fusc (N + 1) ∧
      ∀ m n : ℕ, m + n = N →
        ((Finset.range (N + 1)).filter fun m' => T m' (N - m') = T m n).card =
          2 ^ bitCount (m ^^^ n) := by
  intro N
  constructor
  · have himg : (Finset.range (N + 1)).image (fun m => T m (N - m)) =
        (H_set N).image (fun p => V p.1 p.2) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range, H_set, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hsum : (m ^^^ (N - m)) + 2 * (m &&& (N - m)) = N := by
          rw [← add_eq_xor_add_two_and]; omega
        refine ⟨(m ^^^ (N - m), m &&& (N - m)), ⟨⟨by omega, by omega⟩, hsum, xor_and_disjoint m (N - m)⟩, ?_⟩
        exact (T_eq_V m (N - m)).symm
      · rintro ⟨⟨X, D⟩, ⟨_, hsum, hXD⟩, rfl⟩
        have hcard := fiberSet_card X D hXD
        have hpos : 0 < (fiberSet X D).card := by rw [hcard]; exact Nat.two_pow_pos _
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
        simp only [fiberSet, Finset.mem_filter, Finset.mem_range] at hm
        rw [hsum] at hm
        refine ⟨m, hm.1, ?_⟩
        rw [T_eq_V m (N - m), hm.2.1, hm.2.2]
    rw [himg, Finset.card_image_of_injOn, H_set_card]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, H_set, Finset.mem_filter] at hp₁ hp₂
    have ⟨h1, h2⟩ := V_inj hp₁.2.2 hp₂.2.2 heq
    ext <;> [exact h1; exact h2]
  · intro m n hmn
    let X := m ^^^ n; let D := m &&& n
    have hXD : X &&& D = 0 := xor_and_disjoint m n
    have hsum : X + 2 * D = N := by rw [← add_eq_xor_add_two_and]; exact hmn
    have hfilt : ((Finset.range (N + 1)).filter fun m' => T m' (N - m') = T m n) = fiberSet X D := by
      ext m'
      simp only [Finset.mem_filter, Finset.mem_range, fiberSet, hsum]
      constructor
      · rintro ⟨hm', heq⟩
        refine ⟨hm', ?_⟩
        rw [T_eq_V, T_eq_V] at heq
        exact V_inj (xor_and_disjoint m' (N - m')) hXD heq
      · rintro ⟨hm', h1, h2⟩
        refine ⟨hm', ?_⟩
        rw [T_eq_V, T_eq_V, h1, h2]
    rw [hfilt, fiberSet_card X D hXD]

end OMA.P_oeis_a223541

theorem OMA.solution : type_of% @OMA.S_oeis_a223541.main :=
  OMA.P_oeis_a223541.proof_main

