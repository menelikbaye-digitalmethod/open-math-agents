import OMAReductions.R_oeis_a102483_R1

namespace TernaryPrefix

-- The modulus retains the first sixty ternary digits.
abbrev modulus : ℕ := 42391158275216203514294433201

def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | s + 1, x => (Nat.beq (Nat.mod x 3) 0) || scan s (Nat.div x 3)

lemma scan_sound {s x : ℕ} (h : scan s x = true) :
    ∃ i < s, x / 3 ^ i % 3 = 0 := by
  induction s generalizing x with
  | zero => cases h
  | succ s ih =>
    rcases Bool.or_eq_true_iff.mp h with hz | hs
    · refine ⟨0, by omega, ?_⟩
      rw [pow_zero, Nat.div_one]
      exact Nat.eq_of_beq_eq_true hz
    · change scan s (x / 3) = true at hs
      obtain ⟨i, hi, hd⟩ := ih hs
      exact ⟨i + 1, by omega, by simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hd⟩

lemma digit_sound {k x j : ℕ} (hk : 10000 ≤ k) (hj : j < 60)
    (hc : 2 ^ k ≡ x [MOD 3 ^ (j + 1)]) (hz : x / 3 ^ j % 3 = 0) :
    0 ∈ Nat.digits 3 (2 ^ k) := by
  apply TernaryZero.mem_of_digit j
  · apply Nat.div_pos _ (by positivity)
    calc 3 ^ j ≤ 3 ^ 60 := Nat.pow_le_pow_right (by decide) hj.le
      _ ≤ 2 ^ 100 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← TernaryZero.digMod (2 ^ k) j (j + 1) (by omega)]
    rw [show 2 ^ k % 3 ^ (j + 1) = x % 3 ^ (j + 1) from hc,
      TernaryZero.digMod x j (j + 1) (by omega), hz]

-- At depth j, r represents the exponent modulo its period and x represents 2 ^ r.
def Covers (j : ℕ) (test : ℕ → ℕ → Bool) : Prop :=
  ∀ k r x : ℕ, 10000 ≤ k → k ≤ 10 ^ 9 → k % (2 * 3 ^ j) = r →
    2 ^ r ≡ x [MOD modulus] → test r x = true → 0 ∈ Nat.digits 3 (2 ^ k)

-- At depth 19 the period exceeds the upper bound, so r is the only candidate.
def leaf (r x : ℕ) : Bool :=
  (Nat.ble 1000000001 r) || (Nat.ble r 9999) || scan 41 (Nat.div x 1162261467)

lemma leaf_sound : Covers 19 leaf := by
  intro k r x hk hb hr hx h
  have hlt : k < 2 * 3 ^ 19 := lt_of_le_of_lt hb (by decide)
  rw [Nat.mod_eq_of_lt hlt] at hr
  subst r
  have hs : scan 41 (x / 3 ^ 19) = true := by
    rcases Bool.or_eq_true_iff.mp h with hbad | hscan
    · rcases Bool.or_eq_true_iff.mp hbad with hhi | hlo
      · exact (Nat.not_lt_of_ge hb (Nat.le_of_ble_eq_true hhi)).elim
      · exact (Nat.not_lt_of_ge hk (Nat.le_of_ble_eq_true hlo)).elim
    · exact hscan
  obtain ⟨i, hi, hd⟩ := scan_sound hs
  apply digit_sound hk (j := 19 + i) (x := x) (by omega)
  · exact hx.of_dvd (pow_dvd_pow 3 (by omega : 19 + i + 1 ≤ 60))
  · simpa only [pow_add, ← Nat.div_div_eq_div_mul] using hd

-- The three lifts add 0, p, and q to r, with p = 2 * d and q = 2 * p.
-- Multiplication by u and v updates x for the two nontrivial lifts.
def node (d p q u v : ℕ) (next : ℕ → ℕ → Bool) (r x : ℕ) : Bool :=
  (Nat.beq (Nat.mod (Nat.div x d) 3) 0) || (next r x &&
    next (Nat.add r p) (Nat.mod (Nat.mul x u) modulus) &&
    next (Nat.add r q) (Nat.mod (Nat.mul x v) modulus))

lemma node_sound {j u v : ℕ} {next : ℕ → ℕ → Bool} (hj : j < 60)
    (hu : 2 ^ (2 * 3 ^ j) ≡ u [MOD modulus])
    (hv : 2 ^ (2 * 3 ^ j * 2) ≡ v [MOD modulus])
    (hn : Covers (j + 1) next) : Covers j (node (3 ^ j) (2 * 3 ^ j) (2 * 3 ^ j * 2) u v next) := by
  intro k r x hk hb hr hx h
  rcases Bool.or_eq_true_iff.mp h with hz | hs
  · apply digit_sound hk hj _ (Nat.eq_of_beq_eq_true hz)
    exact ((hr ▸ TernaryZero.perK j k) : 2 ^ k ≡ 2 ^ r [MOD 3 ^ (j + 1)]).trans
      (hx.of_dvd (pow_dvd_pow 3 (by omega : j + 1 ≤ 60)))
  · rcases Bool.and_eq_true_iff.mp hs with ⟨hab, hc⟩
    rcases Bool.and_eq_true_iff.mp hab with ⟨ha, hbb⟩
    have he : k % (2 * 3 ^ (j + 1)) = r + 2 * 3 ^ j * (k / (2 * 3 ^ j) % 3) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mod_mul, hr]
    have ht := Nat.mod_lt (k / (2 * 3 ^ j)) (by decide : 0 < 3)
    interval_cases t : k / (2 * 3 ^ j) % 3
    · exact hn k r x hk hb (by simpa [t] using he) hx ha
    · apply hn k _ _ hk hb (by simpa [t] using he) _ hbb
      change 2 ^ (r + 2 * 3 ^ j) ≡ x * u % modulus [MOD modulus]
      rw [pow_add]
      exact (hx.mul hu).trans (Nat.mod_modEq _ _).symm
    · apply hn k _ _ hk hb (by simpa [t] using he) _ hc
      change 2 ^ (r + 2 * 3 ^ j * 2) ≡ x * v % modulus [MOD modulus]
      rw [pow_add]
      exact (hx.mul hv).trans (Nat.mod_modEq _ _).symm

def strideFactor : ℕ → ℕ
  | 0 => 4
  | j + 1 => strideFactor j ^ 3 % modulus

lemma stride_sound (j : ℕ) : 2 ^ (2 * 3 ^ j) ≡ strideFactor j [MOD modulus] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, ← Nat.mul_assoc, pow_mul, strideFactor]
    exact (ih.pow 3).trans (Nat.mod_modEq _ _).symm

lemma stride_twice (j : ℕ) : 2 ^ (2 * 3 ^ j * 2) ≡ strideFactor j ^ 2 % modulus [MOD modulus] := by
  rw [pow_mul]
  exact ((stride_sound j).pow 2).trans (Nat.mod_modEq _ _).symm

-- Store the powers, periods, and multipliers as numerals for kernel evaluation.
-- The induction in levels_sound verifies every entry against strideFactor.
def level18 := node 387420489 774840978 1549681956 5683471810234212719002638196 11295551467866816424790514154 leaf
def level17 := node 129140163 258280326 516560652 36191384650937538216347033746 34054160155471498317480861427 level18
def level16 := node 43046721 86093442 172186884 22825967103746736242142386503 9096405187612010652331788097 level17
def level15 := node 14348907 28697814 57395628 1269847345623872938762677553 5306455370632998197782349659 level16
def level14 := node 4782969 9565938 19131876 14907740997429772786119085066 10488596686641863863314875497 level15
def level13 := node 1594323 3188646 6377292 18829275478793858499219997111 33039430733195190953236537705 level14
def level12 := node 531441 1062882 2125764 33537293461637158484599573168 24500773064944736538754289752 level13
def level11 := node 177147 354294 708588 38815818760013702525205417217 6248918548244644145731684612 level12
def level10 := node 59049 118098 236196 19443298092587642752969204369 3201904408258953714008854720 level11
def level9 := node 19683 39366 78732 14932642193269519158080632639 40306637407865003054373068380 level10
def level8 := node 6561 13122 26244 5945767783225307555075002252 29528681978080511495140679713 level9
def level7 := node 2187 4374 8748 2750380539490625787989200126 24286235828321122960097444464 level8
def level6 := node 729 1458 2916 30077291377216763881306566922 24408271902510274117405749202 level7
def level5 := node 243 486 972 42252424122953174496265199179 36633763414182650315119401592 level6
def level4 := node 81 162 324 40959180926792990525618187157 9979036342165183817275932097 level5
def level3 := node 27 54 108 18014398509481984 14237061646688881232134422601 level4
def level2 := node 9 18 36 262144 68719476736 level3
def level1 := node 3 6 12 64 4096 level2
def level0 := node 1 2 4 4 16 level1

lemma levels_sound : Covers 0 level0 := by
  iterate 19 apply node_sound (by decide) (stride_sound _) (stride_twice _)
  exact leaf_sound

lemma children {d p q u v r x : ℕ} {next : ℕ → ℕ → Bool}
    (ha : next r x = true) (hb : next (Nat.add r p) (Nat.mod (Nat.mul x u) modulus) = true)
    (hc : next (Nat.add r q) (Nat.mod (Nat.mul x v) modulus) = true) :
    node d p q u v next r x = true := by simp only [node, ha, hb, hc, Bool.and_self, Bool.or_true]

lemma pruned {d p q u v r x : ℕ} {next : ℕ → ℕ → Bool}
    (h : Nat.beq (Nat.mod (Nat.div x d) 3) 0 = true) :
    node d p q u v next r x = true := by simp only [node, h, Bool.true_or]

-- Check the surviving subtrees separately after the first four levels.
set_option maxHeartbeats 8000000 in
lemma roots_checked : level0 0 1 = true ∧ level0 1 2 = true := by
  constructor <;>
    iterate 4 (all_goals first | apply pruned; rfl | apply children)
  all_goals as_aux_lemma => decide +kernel

end TernaryPrefix

theorem OMA.solution : OMA.R_oeis_a102483_R1.H1 := by
  intro k hk hb _
  have hpar := Nat.mod_lt k (by decide : 0 < 2)
  interval_cases t : k % 2
  · exact TernaryPrefix.levels_sound k 0 1 hk hb (by simpa using t) (by decide)
      TernaryPrefix.roots_checked.1
  · exact TernaryPrefix.levels_sound k 1 2 hk hb (by simpa using t) (by decide)
      TernaryPrefix.roots_checked.2
