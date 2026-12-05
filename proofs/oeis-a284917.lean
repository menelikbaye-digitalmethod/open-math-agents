import OMAStatements.S_oeis_a284917

namespace TaxicabMarks

open OMA.S_oeis_a284917

def Rising (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → a i ≤ a j

def Greedy (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → Good a n ∧ ∀ m, 0 < m → m < a n → ¬ Good (Function.update a n m) n

lemma rising_dist (a : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) (h : a i ≤ a j) :
    dist a i j = ((j : ℤ) + a j) - (i + a i) := by
  unfold OMA.S_oeis_a284917.dist
  rw [abs_of_nonpos (show (i : ℤ) - j ≤ 0 by omega),
      abs_of_nonpos (show (a i : ℤ) - a j ≤ 0 by omega)]
  omega

lemma first_heights {a : ℕ → ℕ} (pos : ∀ n, 1 ≤ n → 0 < a n) (greedy : Greedy a) :
    a 1 = 1 ∧ a 2 = 1 := by
  have good (b : ℕ → ℕ) (n : ℕ) (hn : n ≤ 2) : Good b n := by
    intro i j k l hi hij hj hk hkl hl _
    constructor <;> omega
  have one (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 2) : a n = 1 := by
    have := pos n hn
    by_contra h
    exact (greedy n hn).2 1 (by decide) (by omega) (good _ n hb)
  exact ⟨one 1 (by decide) (by decide), one 2 (by decide) (by decide)⟩

/-- On a rising prefix, rejecting a new largest mark gives an equality between
its difference from an old mark and a difference between two old marks. -/
lemma blocked_mark {a : ℕ → ℕ} {s M : ℕ} (good : Good a s) (rise : Rising a s)
    (high : ∀ i, 1 ≤ i → i < s → a i ≤ M) (bad : ¬ Good (Function.update a s M) s) :
    ∃ i k l : ℕ, 1 ≤ i ∧ i < s ∧ 1 ≤ k ∧ k < l ∧ l < s ∧
      (s + M) + (k + a k) = (i + a i) + (l + a l) := by
  let b := Function.update a s M
  have old (i j : ℕ) (hi : i < j) (hj : j < s) : dist b i j = dist a i j := by
    simp [b, OMA.S_oeis_a284917.dist, Function.update_of_ne (hi.trans hj).ne,
      Function.update_of_ne hj.ne]
  have fresh (i : ℕ) (hi : 1 ≤ i) (his : i < s) :
      dist b i s = ((s : ℤ) + M) - (i + a i) := by
    have le : b i ≤ b s := by simpa [b, Function.update_of_ne his.ne] using high i hi his
    simpa [b, Function.update_of_ne his.ne] using rising_dist b his.le le
  by_contra no_witness
  apply bad
  change Good b s
  intro i j k l hi hij hj hk hkl hl he
  by_cases hjs : j = s
  · subst j
    by_cases hls : l = s
    · subst l
      rw [fresh i hi hij, fresh k hk hkl] at he
      rcases le_total i k with h | h
      · have := rise i k hi h hkl.le
        exact ⟨by omega, rfl⟩
      · have := rise k i hk h hij.le
        exact ⟨by omega, rfl⟩
    · rw [fresh i hi hij, old k l hkl (by omega),
        rising_dist a hkl.le (rise k l hk hkl.le hl)] at he
      exact (no_witness ⟨i, k, l, hi, hij, hk, hkl, by omega, by omega⟩).elim
  · by_cases hls : l = s
    · subst l
      rw [fresh k hk hkl, old i j hij (by omega),
        rising_dist a hij.le (rise i j hi hij.le hj)] at he
      exact (no_witness ⟨k, i, j, hk, hkl, hi, hij, by omega, by omega⟩).elim
    · rw [old i j hij (by omega), old k l hkl (by omega)] at he
      exact good i j k l hi hij hj hk hkl hl he

/-- A mark equality from greedy rejection also rules out a point below the
prefix. Parity supplies an integral index at which two distances coincide. -/
lemma parity_obstruction {a : ℕ → ℕ} {t i k l : ℕ} (good : Good a t)
    (rise : Rising a (t - 1)) (hi : 1 ≤ i) (hit : i < t) (hk : 1 ≤ k)
    (hkl : k < l) (hlt : l < t)
    (bi : i + a i < t + a t) (bl : l + a l < t + a t)
    (sum : (t + a t) + (k + a k) = (i + a i) + (l + a l)) : False := by
  have hki : k < i := by
    by_contra! le
    have := rise i k hi le (by omega)
    omega
  have above_i : a t < a i := by
    by_contra! le
    have eqd : dist a i t = dist a k l := by
      rw [rising_dist a hit.le le, rising_dist a hkl.le (rise k l hk hkl.le (by omega))]
      omega
    have := (good i t k l hi hit le_rfl hk hkl hlt.le eqd).2
    omega
  have above_l : a t < a l := by
    by_contra! le
    have eqd : dist a l t = dist a k i := by
      rw [rising_dist a hlt.le le, rising_dist a hki.le (rise k i hk hki.le (by omega))]
      omega
    have := (good l t k i (by omega) hlt le_rfl hk hki hit.le eqd).2
    omega
  have reflect (v r : ℕ) (hv : 1 ≤ v) (hvr : v ≤ r) (above : a t ≤ a r)
      (lower : 2 * r + a t < t + (v + a v)) (upper : v + a v < t + a t)
      (even : (t + (v + a v) - a t) % 2 = 0) : False := by
    let j := (t + (v + a v) - a t) / 2
    have middle : 2 * j + a t = t + (v + a v) := by dsimp [j]; omega
    have hrj : r < j := by omega
    have hjt : j < t := by omega
    have high_j := above.trans (rise r j (by omega) hrj.le (by omega))
    have eqd : dist a v j = dist a j t := by
      rw [rising_dist a (by omega) (rise v j hv (by omega) (by omega))]
      unfold OMA.S_oeis_a284917.dist
      rw [abs_of_nonpos (show (j : ℤ) - t ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ (a j : ℤ) - a t by omega)]
      omega
    have := (good v j j t hv (by omega) hjt.le (by omega) hjt le_rfl eqd).1
    omega
  by_cases ei : (t + (i + a i) - a t) % 2 = 0
  · exact reflect i i hi le_rfl above_i.le (by omega) bi ei
  by_cases el : (t + (l + a l) - a t) % 2 = 0
  · exact reflect l l (by omega) le_rfl above_l.le (by omega) bl el
  have ek : (t + (k + a k) - a t) % 2 = 0 := by omega
  rcases le_total i l with h | h
  · exact reflect k i hk hki.le above_i.le (by omega) (by omega) ek
  · exact reflect k l hk hkl.le above_l.le (by omega) (by omega) ek

lemma next_rises {a : ℕ → ℕ} (pos : ∀ n, 1 ≤ n → 0 < a n) (greedy : Greedy a)
    {n : ℕ} (hn : 2 ≤ n) (rise : Rising a n) : a n < a (n + 1) := by
  obtain ⟨h₁, h₂⟩ := first_heights pos greedy
  let t := n + 1
  have ht : t = n + 1 := rfl
  have good : Good a t := (greedy t (by omega)).1
  have pt : 0 < a t := pos t (by omega)
  change a n < a t
  by_contra! drop
  have strict : a t < a n := by
    by_contra! le
    have eqd : dist a 1 2 = dist a n t := by
      rw [rising_dist a (by decide) (show a 1 ≤ a 2 by omega),
        rising_dist a (by omega) le]
      omega
    have := (good 1 2 n t (by decide) (by decide) (by omega) (by omega)
      (by omega) le_rfl eqd).1
    omega
  have distinct (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) : r + a r ≠ t + a t := by
    intro he
    have hr₂ : 1 < r := by
      by_contra! h
      have : r = 1 := by omega
      subst r
      omega
    have eqd : dist a 1 r = dist a 1 t := by
      rw [rising_dist a hr (rise 1 r (by decide) hr hrn),
        rising_dist a (by omega) (show a 1 ≤ a t by omega)]
      omega
    have := (good 1 r 1 t (by decide) hr₂ (by omega) (by decide)
      (by omega) le_rfl eqd).2
    omega
  have last : t + a t < n + a n := by
    have := distinct n (by omega) le_rfl
    omega
  have exists_mark : ∃ r, 1 ≤ r ∧ t + a t < r + a r := ⟨n, by omega, last⟩
  let s := Nat.find exists_mark
  obtain ⟨hs_pos, after⟩ := Nat.find_spec exists_mark
  change 1 ≤ s at hs_pos
  change t + a t < s + a s at after
  have hsn : s ≤ n := Nat.find_min' exists_mark ⟨by omega, last⟩
  have hs : 2 ≤ s := by
    by_contra! small
    have h : s = 1 := by omega
    rw [h, h₁] at after
    omega
  have before (i : ℕ) (hi : 1 ≤ i) (his : i < s) : i + a i < t + a t := by
    have minimal := Nat.find_min exists_mark (show i < Nat.find exists_mark from his)
    have neq := distinct i hi (by omega)
    omega
  let M := t + a t - s
  have mark_eq : s + M = t + a t := by dsimp [M]; omega
  have prev := before (s - 1) (by omega) (by omega)
  have below (i : ℕ) (hi : 1 ≤ i) (his : i < s) : a i ≤ M := by
    have := rise i (s - 1) hi (by omega) (by omega)
    omega
  have bad := (greedy s hs_pos).2 M (by omega) (by omega)
  obtain ⟨i, k, l, hi, his, hk, hkl, hls, he⟩ := blocked_mark (greedy s hs_pos).1
    (fun i j hi hij hj => rise i j hi hij (hj.trans hsn)) below bad
  exact parity_obstruction good (by simpa [ht] using rise) hi (by omega) hk hkl (by omega)
    (before i hi his) (before l (by omega) hls) (by omega)

end TaxicabMarks

theorem OMA.solution : type_of% @OMA.S_oeis_a284917.main := by
  intro a pos greedy
  obtain ⟨h₁, h₂⟩ := TaxicabMarks.first_heights pos greedy
  have all_rising : ∀ n, TaxicabMarks.Rising a n := by
    intro n
    induction n with
    | zero => intro i j hi hij hj; omega
    | succ n ih =>
      intro i j hi hij hj
      by_cases hjn : j ≤ n
      · exact ih i j hi hij hjn
      have hj' : j = n + 1 := by omega
      subst j
      by_cases hin : i ≤ n
      · apply (ih i n hi hin le_rfl).trans
        by_cases hn : 2 ≤ n
        · exact (TaxicabMarks.next_rises pos greedy hn ih).le
        · have h : n = 1 := by omega
          subst n
          exact show a 1 ≤ a 2 by omega
      · have h : i = n + 1 := by omega
        simp [h]
  exact fun n hn => TaxicabMarks.next_rises pos greedy hn (all_rising n)

