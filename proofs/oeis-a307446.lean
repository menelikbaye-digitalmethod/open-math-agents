import OMAStatements.S_oeis_a307446

/-!
The matching uses the octagon spanned by the two centered lattice squares.
For regular translates, two alternatives from the same lattice differ by a
unit step. Successive alternatives give a return map in the overlap of the
octagon with a unit translate. Its self-induced square map preserves the
parity that rules out an imbalanced finite path. Finite Hall conditions then
pass to the required translate using the closed distance bound.
-/


/- The normalized square return map and its self-induced copy. -/

namespace Nagel

def trace {S : Type} (step : S → Sum Bool (Bool × S)) : ℕ → S → Option Bool
  | 0, p => match step p with
    | .inl b => some b
    | .inr _ => none
  | n + 1, p => match step p with
    | .inl _ => none
    | .inr (c, q) => (trace step n q).map (Bool.xor c)

lemma trace_stop {S : Type} {step : S → Sum Bool (Bool × S)} {n : ℕ}
    {p : S} {b c : Bool} (hs : step p = .inl c)
    (ht : trace step n p = some b) : b = c := by
  cases n <;> simp_all [trace]

lemma trace_next {S : Type} {step : S → Sum Bool (Bool × S)} {n : ℕ}
    {p q : S} {b c : Bool} (hs : step p = .inr (c, q))
    (ht : trace step n p = some b) :
    ∃ m, n = m + 1 ∧ trace step m q = some (Bool.xor c b) := by
  cases n with
  | zero => simp [trace, hs] at ht
  | succ n =>
    refine ⟨n, rfl, ?_⟩
    cases hq : trace step n q with
    | none => simp [trace, hs, hq] at ht
    | some z =>
      cases c <;> cases z <;> cases b <;> simp_all [trace]

lemma trace_advance {S : Type} {step : S → Sum Bool (Bool × S)} {n : ℕ}
    {p q : S} {b c : Bool} (hs : step p = .inr (c, q))
    (ht : trace step n q = some (Bool.xor c b)) :
    trace step (n+1) p = some b := by
  cases b <;> cases c <;> simp_all [trace]

noncomputable def sqStep (k : ℝ) (p : ℝ × ℝ) : Sum Bool (Bool × (ℝ × ℝ)) :=
  if p.1 + p.2 > 1 + k then .inl false
  else if k ≤ p.2 then .inr (true, 1+k-p.2, 1-p.1)
  else if 1-k ≤ p.1-p.2 then .inr (false, k-p.2, p.1)
  else .inl true

def band (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (k + (1-k)*p.1, (1-k)*p.2)

lemma sq_bad {k x y : ℝ} (h : 1+k < x+y) :
    sqStep k (x,y) = .inl false := by simp [sqStep, h]

lemma sq_good {k x y : ℝ} (h : x+y ≤ 1+k) (h' : y < k) (h'' : x-y < 1-k) :
    sqStep k (x,y) = .inl true := by simp [sqStep, not_lt_of_ge h, not_le.mpr h', not_le.mpr h'']

lemma sq_one {k x y : ℝ} (h : x+y ≤ 1+k) (h' : k ≤ y) :
    sqStep k (x,y) = .inr (true, 1+k-y, 1-x) := by simp [sqStep, not_lt_of_ge h, h']

lemma sq_two {k x y : ℝ} (h : x+y ≤ 1+k) (h' : y < k) (h'' : 1-k ≤ x-y) :
    sqStep k (x,y) = .inr (false, k-y, x) := by simp [sqStep, not_lt_of_ge h, not_le.mpr h', h'']

lemma band_pair {k u v : ℝ} (hk : 7/10 < k) (hk' : k < 3/4)
    (hu : 0 ≤ u) (hu' : u ≤ 1-k) (hv : 0 ≤ v) (hv' : v < k)
    (hm : 1-k ≤ k+u-v) :
    sqStep k (k+u,v) = .inr (false, k-v,k+u) ∧
    sqStep k (k-v,k+u) = .inr (true, 1-u,1-k+v) := by
  constructor
  · exact sq_two (by linarith) hv' hm
  · have h := sq_one (k := k) (x := k-v) (y := k+u) (by linarith) (by linarith)
    rw [show 1+k-(k+u) = 1-u by ring, show 1-(k-v) = 1-k+v by ring] at h
    exact h

lemma band_pair_trace {k u v : ℝ} {n : ℕ} {b : Bool} (hk : 7/10 < k) (hk' : k < 3/4)
    (hu : 0 ≤ u) (hu' : u ≤ 1-k) (hv : 0 ≤ v) (hv' : v < k)
    (hm : 1-k ≤ k+u-v)
    (ht : trace (sqStep k) n (k+u,v) = some b) :
    ∃ m, n = m+2 ∧ trace (sqStep k) m (k+(1-k-u),v+(1-k)) = some (!b) := by
  obtain ⟨h1,h2⟩ := band_pair hk hk' hu hu' hv hv' hm
  obtain ⟨m, hm, ht₁⟩ := trace_next h1 ht
  obtain ⟨l, hl, ht₂⟩ := trace_next h2 ht₁
  refine ⟨l, by omega, ?_⟩
  have hp : ((1-u,1-k+v) : ℝ × ℝ) = (k+(1-k-u),v+(1-k)) := by
    congr 1 <;> ring
  simpa [hp] using ht₂

lemma band_restrict {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4)
    (hk2 : k^2 = 2*(1-k)) :
    ∀ n (x y : ℝ) (b : Bool), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    trace (sqStep k) n (band k (x,y)) = some b →
    ∃ m < n, trace (sqStep k) m (x,y) = some b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y b hx hx' hy hy' ht
    let a := 1-k
    have ha : 0 < a := by dsimp [a]; linarith
    have hak : a*k = k-2*a := by dsimp [a]; nlinarith
    have has : a*(1+k) = 1-2*a := by dsimp [a]; nlinarith
    have hthird : a*a = 3*a-k := by dsimp [a]; nlinarith
    have hu : 0 ≤ a*x := mul_nonneg ha.le hx
    have hu' : a*x ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx')]
    have hv : 0 ≤ a*y := mul_nonneg ha.le hy
    have hv' : a*y ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hy')]
    change trace (sqStep k) n (k+a*x,a*y) = some b at ht
    obtain ⟨n₁, hn₁, ht₁⟩ :=
      band_pair_trace hk hk' hu hu' hv (by dsimp [a] at *; linarith)
        (by dsimp [a] at *; linarith) ht
    change trace (sqStep k) n₁ (k+(a-a*x),a*y+a) = some (!b) at ht₁
    by_cases hsum : 1+k < x+y
    · have hstrict : a*(1+k) < a*(x+y) := mul_lt_mul_of_pos_left hsum ha
      have hs : sqStep k (k+(a-a*x),a*y+a) = .inl true :=
        sq_good (by dsimp [a] at *; linarith) (by dsimp [a] at *; linarith)
          (by dsimp [a] at *; linarith)
      have hb := trace_stop hs ht₁
      refine ⟨0, by omega, ?_⟩
      cases b <;> simp_all [trace, sq_bad hsum]
    · have hsum' := le_of_not_gt hsum
      have hweak : a*(x+y) ≤ a*(1+k) := mul_le_mul_of_nonneg_left hsum' ha.le
      obtain ⟨n₂, hn₂, ht₂⟩ := band_pair_trace hk hk'
        (by dsimp [a] at *; linarith) (by dsimp [a] at *; linarith)
        (by dsimp [a] at *; linarith) (by dsimp [a] at *; linarith)
        (by dsimp [a] at *; linarith) ht₁
      have hp₂ : (k + (1-k-(a-a*x)), a*y+a+(1-k)) = (k+a*x,a*y+2*a) := by
        congr 1 <;> dsimp [a] <;> ring
      rw [hp₂, Bool.not_not] at ht₂
      by_cases hyk : k ≤ y
      · have hya : a*k ≤ a*y := mul_le_mul_of_nonneg_left hyk ha.le
        obtain ⟨m, hm, ht₃⟩ := trace_next
          (sq_one (k := k) (x := k+a*x) (y := a*y+2*a)
            (by dsimp [a] at *; linarith) (by linarith)) ht₂
        have hp : (1+k-(a*y+2*a),1-(k+a*x)) = band k (1+k-y,1-x) := by
          simp only [band, Prod.mk.injEq]
          change 1+k-(a*y+2*a) = k+a*(1+k-y) ∧ 1-(k+a*x) = a*(1-x)
          constructor
          · linarith
          · dsimp [a]; ring
        rw [hp] at ht₃
        obtain ⟨j, hj, htrace⟩ := ih m (by omega) (1+k-y) (1-x) (!b)
          (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using ht₃)
        exact ⟨j+1, by omega, trace_advance (sq_one hsum' hyk) (by simpa using htrace)⟩
      · have hyk' : y < k := lt_of_not_ge hyk
        have hya : a*y < a*k := mul_lt_mul_of_pos_left hyk' ha
        by_cases hdiff : a ≤ x-y
        · have hd : a*a ≤ a*(x-y) := mul_le_mul_of_nonneg_left hdiff ha.le
          obtain ⟨n₃, hn₃, ht₃⟩ := band_pair_trace hk hk' hu hu'
            (by dsimp [a] at *; linarith) (by linarith) (by dsimp [a] at *; linarith) ht₂
          have hp₃ : (k+(1-k-a*x),a*y+2*a+(1-k)) = (k+(a-a*x),a*y+3*a) := by
            congr 1 <;> dsimp [a] <;> ring
          rw [hp₃] at ht₃
          obtain ⟨m, hm, ht₄⟩ := trace_next
            (sq_one (k := k) (x := k+(a-a*x)) (y := a*y+3*a)
              (by dsimp [a] at *; linarith) (by dsimp [a] at *; linarith)) ht₃
          have hp : (1+k-(a*y+3*a),1-(k+(a-a*x))) = band k (k-y,x) := by
            simp only [band, Prod.mk.injEq]
            change 1+k-(a*y+3*a) = k+a*(k-y) ∧ 1-(k+(a-a*x)) = a*x
            constructor
            · dsimp [a] at *; linarith
            · dsimp [a]; ring
          rw [hp] at ht₄
          obtain ⟨j, hj, htrace⟩ := ih m (by omega) (k-y) x b
            (by linarith) (by linarith) hx hx' (by simpa using ht₄)
          exact ⟨j+1, by omega, trace_advance (sq_two hsum' hyk' hdiff) (by simpa using htrace)⟩
        · have hd : a*(x-y) < a*a := mul_lt_mul_of_pos_left (lt_of_not_ge hdiff) ha
          have hs : sqStep k (k+a*x,a*y+2*a) = .inl true :=
            sq_good (by dsimp [a] at *; linarith) (by linarith)
              (by dsimp [a] at *; linarith)
          have hb := trace_stop hs ht₂
          exact ⟨0, by omega, by simp [trace, sq_good hsum' hyk' (lt_of_not_ge hdiff), hb]⟩

lemma square_small {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) :
    ∀ n x y b, 0 ≤ x → x < k → 0 < y → y < k →
      trace (sqStep k) n (x,y) = some b → b = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y b hx hx' hy hy' ht
    by_cases h : 1-k ≤ x-y
    · obtain ⟨m, hm, ht'⟩ := trace_next (sq_two (by linarith) hy' h) ht
      exact ih m (by omega) (k-y) x b (by linarith) (by linarith) (by linarith) hx' (by simpa using ht')
    · exact trace_stop (sq_good (by linarith) hy' (lt_of_not_ge h)) ht

lemma square_entry {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) (hk2 : k^2 = 2*(1-k)) :
    ∀ n x y b, 0 ≤ x → x ≤ 1 → 0 < y → y ≤ 1 → x+y < 1 →
      trace (sqStep k) n (x,y) = some b → b = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y b hx hx' hy hy' hs ht
    by_cases hyk : k ≤ y
    · obtain ⟨m, hm, ht'⟩ := trace_next (sq_one (by linarith) hyk) ht
      have hb := trace_stop (sq_bad (k := k) (x := 1+k-y) (y := 1-x) (by linarith)) ht'
      cases b <;> simp_all
    · by_cases hxk : k ≤ x
      · let a := 1-k
        have ha : 0 < a := by dsimp [a]; linarith
        let X := (x-k)/a
        let Y := y/a
        have hX : 0 ≤ X := div_nonneg (sub_nonneg.mpr hxk) ha.le
        have hY : 0 < Y := div_pos hy ha
        have hX' : X ≤ 1 := (div_le_iff₀ ha).mpr (by dsimp [a]; linarith)
        have hY' : Y ≤ 1 := (div_le_iff₀ ha).mpr (by dsimp [a]; linarith)
        have hXY : X+Y < 1 := by
          change (x-k)/a + y/a < 1
          rw [← add_div]
          exact (div_lt_iff₀ ha).mpr (by dsimp [a]; linarith)
        have hp : band k (X,Y) = (x,y) := by
          simp only [band, Prod.mk.injEq]
          change k+a*((x-k)/a) = x ∧ a*(y/a) = y
          constructor <;> field_simp <;> ring
        rw [← hp] at ht
        obtain ⟨m, hm, htrace⟩ := band_restrict hk hk' hk2 n X Y b hX hX' hY.le hY' ht
        exact ih m hm X Y b hX hX' hY hY' hXY htrace
      · exact square_small hk hk' n x y b hx (lt_of_not_ge hxk) hy (lt_of_not_ge hyk) ht

end Nagel

/- First returns in the triangular section and their parities. -/

namespace Nagel

noncomputable def triStep (k : ℝ) (p : ℝ × ℝ) : Sum Bool (Bool × (ℝ × ℝ)) :=
  if k < p.2-p.1 then .inl false
  else if k ≤ p.2 then .inr (true, p.2-k, p.1)
  else if p.1+p.2 ≤ k then .inr (false, 1-k+p.2, 1-p.1)
  else .inl false

lemma tri_P {k u v : ℝ} (h : v-u ≤ k) (hv : k ≤ v) :
    triStep k (u,v) = .inr (true,v-k,u) := by simp [triStep, not_lt_of_ge h, hv]

lemma tri_Q {k u v : ℝ} (h : v-u ≤ k) (hv : v < k) (hs : u+v ≤ k) :
    triStep k (u,v) = .inr (false,1-k+v,1-u) := by
  simp [triStep, not_lt_of_ge h, not_le.mpr hv, hs]

lemma tri_stop {k u v : ℝ} (h : v-u ≤ k) (hv : v < k) (hs : k < u+v) :
    triStep k (u,v) = .inl false := by
  simp [triStep, not_lt_of_ge h, not_le.mpr hv, not_le.mpr hs]

lemma tri_G {k u v : ℝ} {n : ℕ} {b : Bool} (hu : 0 ≤ u) (hu' : u ≤ 1-k)
    (hv₀ : 0 ≤ v) (hv : v < k) (hs : u+v ≤ k)
    (ht : trace (triStep k) n (u,v) = some b) :
    ∃ m, n = m+2 ∧ trace (triStep k) m (1-k-u,1-k+v) = some (!b) := by
  obtain ⟨n₁, hn₁, ht₁⟩ := trace_next (tri_Q (by linarith) hv hs) ht
  obtain ⟨m, hm, ht₂⟩ := trace_next (tri_P (k := k) (u := 1-k+v) (v := 1-u)
    (by linarith) (by linarith)) ht₁
  have hp : (1-u-k,1-k+v) = (1-k-u,1-k+v) := by congr 1 <;> ring
  exact ⟨m, by omega, by simpa [hp] using ht₂⟩

lemma tri_H {k u v : ℝ} {n : ℕ} {b : Bool} (hk : 7/10 < k)
    (hu : 0 ≤ u) (hu' : u ≤ 1-k) (hv : k ≤ v) (hv' : v ≤ 1) (hd : v-u ≤ k)
    (ht : trace (triStep k) n (u,v) = some b) :
    ∃ m, n = m+3 ∧ trace (triStep k) m (1-v,1-k+u) = some b := by
  obtain ⟨n₁, hn₁, ht₁⟩ := trace_next (tri_P hd hv) ht
  obtain ⟨m, hm, ht₂⟩ := tri_G (k := k) (u := v-k) (v := u)
    (by linarith) (by linarith) hu (by linarith) (by linarith) ht₁
  have hp : (1-k-(v-k),1-k+u) = (1-v,1-k+u) := by congr 1 <;> ring
  exact ⟨m, by omega, by simpa [hp] using ht₂⟩

def base (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((1-k)*p.1,(1-k)*(1+p.2))

lemma base_restrict {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4)
    (hk2 : k^2 = 2*(1-k)) :
    ∀ n (x y : ℝ) (b : Bool), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    trace (triStep k) n (base k (x,y)) = some b →
    ∃ m, trace (sqStep k) m (x,y) = some b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y b hx hx' hy hy' ht
    let a := 1-k
    have ha : 0 < a := by dsimp [a]; linarith
    have hak : a*(2+k) = k := by dsimp [a]; nlinarith
    have ha3 : a*a = 3*a-k := by dsimp [a]; nlinarith
    have hu : 0 ≤ a*x := mul_nonneg ha.le hx
    have hu' : a*x ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx')]
    have hv : a ≤ a*(1+y) := by nlinarith [mul_nonneg ha.le hy]
    have hv' : a*(1+y) ≤ 2*a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hy')]
    change trace (triStep k) n (a*x,a*(1+y)) = some b at ht
    by_cases hsum : 1+k < x+y
    · have hstrict := mul_lt_mul_of_pos_left hsum ha
      have hb := trace_stop (tri_stop (k := k) (u := a*x) (v := a*(1+y))
        (by dsimp [a] at *; linarith) (by dsimp [a] at *; linarith) (by linarith)) ht
      exact ⟨0, by simp [trace, sq_bad hsum, hb]⟩
    · have hsum' := le_of_not_gt hsum
      have hweak := mul_le_mul_of_nonneg_left hsum' ha.le
      obtain ⟨n₁, hn₁, ht₁⟩ := tri_G hu hu' (by linarith)
        (by dsimp [a] at *; linarith) (by linarith) ht
      have hp₁ : (1-k-a*x,1-k+a*(1+y)) = (a*(1-x),a*(2+y)) := by
        congr 1 <;> dsimp [a] <;> ring
      rw [hp₁] at ht₁
      have hu₁ : 0 ≤ a*(1-x) := mul_nonneg ha.le (by linarith)
      have hu₁' : a*(1-x) ≤ a := by linarith
      have hv₁' : a*(2+y) ≤ 3*a := by linarith
      have hd₁ : a*(2+y)-a*(1-x) ≤ k := by linarith
      by_cases hyk : k ≤ y
      · have hya := mul_le_mul_of_nonneg_left hyk ha.le
        obtain ⟨m, hm, ht₂⟩ := tri_H hk hu₁ hu₁'
          (by linarith) (by dsimp [a] at *; linarith) hd₁ ht₁
        have hp : (1-a*(2+y),1-k+a*(1-x)) = base k (1+k-y,1-x) := by
          simp only [base, Prod.mk.injEq]
          change 1-a*(2+y) = a*(1+k-y) ∧ 1-k+a*(1-x) = a*(1+(1-x))
          constructor
          · dsimp [a] at *; linarith
          · dsimp [a]; ring
        rw [hp] at ht₂
        obtain ⟨j, ht₃⟩ := ih m (by omega) (1+k-y) (1-x) (!b)
          (by linarith) (by linarith) (by linarith) (by linarith) ht₂
        exact ⟨j+1, trace_advance (sq_one hsum' hyk) (by simpa using ht₃)⟩
      · have hyk' := lt_of_not_ge hyk
        have hya := mul_lt_mul_of_pos_left hyk' ha
        have hv₁ : a*(2+y) < k := by linarith
        by_cases hdiff : a ≤ x-y
        · have hd := mul_le_mul_of_nonneg_left hdiff ha.le
          obtain ⟨n₂, hn₂, ht₂⟩ := tri_G hu₁ hu₁' (by linarith) hv₁ (by linarith) ht₁
          have hp₂ : (1-k-a*(1-x),1-k+a*(2+y)) = (a*x,a*(3+y)) := by
            congr 1 <;> dsimp [a] <;> ring
          rw [hp₂, Bool.not_not] at ht₂
          obtain ⟨m, hm, ht₃⟩ := tri_H hk hu hu'
            (by dsimp [a] at *; linarith [mul_nonneg ha.le hy])
            (by dsimp [a] at *; linarith)
            (by linarith) ht₂
          have hp : (1-a*(3+y),1-k+a*x) = base k (k-y,x) := by
            simp only [base, Prod.mk.injEq]
            change 1-a*(3+y) = a*(k-y) ∧ 1-k+a*x = a*(1+x)
            constructor
            · dsimp [a] at *; linarith
            · dsimp [a]; ring
          rw [hp] at ht₃
          obtain ⟨j, ht₄⟩ := ih m (by omega) (k-y) x b
            (by linarith) (by linarith) hx hx' ht₃
          exact ⟨j+1, trace_advance (sq_two hsum' hyk' hdiff) (by simpa using ht₄)⟩
        · have hd := mul_lt_mul_of_pos_left (lt_of_not_ge hdiff) ha
          have hb := trace_stop (tri_stop hd₁ hv₁ (by linarith)) ht₁
          refine ⟨0, ?_⟩
          cases b <;> simp_all [trace, sq_good hsum' hyk' (lt_of_not_ge hdiff)]

lemma tri_entry {k u v : ℝ} {n : ℕ} {b : Bool} (hk : 7/10 < k) (hk' : k < 3/4)
    (hk2 : k^2 = 2*(1-k)) (hu : 1-k < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hs : u+v < 2-k) (ht : trace (triStep k) n (u,v) = some b) : b = false := by
  let a := 1-k
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : v-u ≤ k := by linarith
  by_cases hp : k ≤ v
  · obtain ⟨m, hm, ht₁⟩ := trace_next (tri_P hd hp) ht
    let x := (v-k)/a
    let y := u/a-1
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hp) ha.le
    have hx' : x ≤ 1 := (div_le_iff₀ ha).mpr (by dsimp [a]; linarith)
    have hy : 0 < y := by
      dsimp [y]
      linarith [(lt_div_iff₀ ha).mpr (show 1*a < u by dsimp [a]; linarith)]
    have hxy : x+y < 1 := by
      change (v-k)/a+(u/a-1) < 1
      have : ((v-k)+u)/a < 2 := (div_lt_iff₀ ha).mpr (by dsimp [a]; linarith)
      rw [add_div] at this
      linarith
    have heq : base k (x,y) = (v-k,u) := by
      simp only [base, Prod.mk.injEq]
      change a*((v-k)/a) = v-k ∧ a*(1+(u/a-1)) = u
      constructor <;> field_simp <;> ring
    rw [← heq] at ht₁
    obtain ⟨j, ht₂⟩ := base_restrict hk hk' hk2 m x y (!b)
      hx (by linarith) hy.le (by linarith) (by simpa using ht₁)
    have hb := square_entry hk hk' hk2 j x y (!b) hx (by linarith) hy (by linarith) hxy ht₂
    cases b <;> simp_all
  · by_cases hq : u+v ≤ k
    · obtain ⟨m, hm, ht₁⟩ := trace_next (tri_Q hd (lt_of_not_ge hp) hq) ht
      have hb := trace_stop (tri_stop (k := k) (u := 1-k+v) (v := 1-u)
        (by linarith) (by linarith) (by linarith)) ht₁
      simpa using hb
    · exact trace_stop (tri_stop hd (lt_of_not_ge hp) (lt_of_not_ge hq)) ht

end Nagel

/- Finite traces from the entry region of the canonical lens. -/

namespace Nagel

noncomputable def lensStep (k : ℝ) (p : ℝ × ℝ) : Sum Bool (Bool × (ℝ × ℝ)) :=
  if 2*p.2 ≤ p.1 then .inr (true,p.1-2*p.2,1+k/2-p.2)
  else if p.1 ≤ p.2 then .inr (true,1-p.1,p.2-p.1)
  else .inl false

lemma lens_A {k x z : ℝ} (h : x < 2*z) (h' : x ≤ z) :
    lensStep k (x,z) = .inr (true,1-x,z-x) :=
  by simp [lensStep, not_le.mpr h, h']

lemma lens_B {k x z : ℝ} (h : 2*z ≤ x) :
    lensStep k (x,z) = .inr (true,x-2*z,1+k/2-z) := by simp [lensStep, h]

lemma lens_stop {k x z : ℝ} (h : x < 2*z) (h' : z < x) :
    lensStep k (x,z) = .inl false := by simp [lensStep, not_le.mpr h, not_le.mpr h']

noncomputable def lowerPoint (p : ℝ × ℝ) : ℝ × ℝ := (p.2,(p.2-p.1)/2)

lemma lens_BA {k u v : ℝ} {n : ℕ} {b : Bool} (hk : 0 < k) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1)
    (ht : trace (lensStep k) n (lowerPoint (u,v)) = some b) :
    ∃ m, n = m+2 ∧ trace (lensStep k) m (1-u,1+k/2-(v+u)/2) = some b := by
  change trace (lensStep k) n (v,(v-u)/2) = some b at ht
  obtain ⟨n₁, hn₁, ht₁⟩ := trace_next (lens_B (k := k) (x := v) (z := (v-u)/2) (by linarith)) ht
  rw [show v-2*((v-u)/2) = u by ring] at ht₁
  obtain ⟨m, hm, ht₂⟩ := trace_next (lens_A (k := k) (x := u) (z := 1+k/2-(v-u)/2)
    (by linarith) (by linarith)) ht₁
  rw [show 1+k/2-(v-u)/2-u = 1+k/2-(v+u)/2 by ring] at ht₂
  exact ⟨m, by omega, by simpa using ht₂⟩

lemma lens_long {k u v : ℝ} {n : ℕ} {b : Bool} (hk : 0 < k) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) (hd : k < v-u)
    (ht : trace (lensStep k) n (lowerPoint (u,v)) = some b) : b = false := by
  obtain ⟨m, hm, ht₁⟩ := lens_BA hk hu huv hv ht
  exact trace_stop (lens_stop (by linarith) (by linarith)) ht₁

lemma lens_lower {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    ∀ n u v b, 0 ≤ u → u ≤ v → v ≤ 1 → v-u ≤ k →
    trace (lensStep k) n (lowerPoint (u,v)) = some b →
    ∃ m, trace (triStep k) m (u,v) = some (!b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v b hu huv hv hd ht
    obtain ⟨n₁, hn₁, ht₁⟩ := lens_BA hk hu huv hv ht
    obtain ⟨n₂, hn₂, ht₂⟩ := trace_next (lens_A (k := k) (x := 1-u) (z := 1+k/2-(v+u)/2)
      (by linarith) (by linarith)) ht₁
    have hp₂ : (1-(1-u),1+k/2-(v+u)/2-(1-u)) = (u,(k-(v-u))/2) := by
      congr 1 <;> ring
    rw [hp₂] at ht₂
    by_cases hvk : k ≤ v
    · have hp : (u,(k-(v-u))/2) = lowerPoint (v-k,u) := by
        apply Prod.ext
        · rfl
        · change (k-(v-u))/2 = (u-(v-k))/2
          ring
      rw [hp] at ht₂
      obtain ⟨m, ht₃⟩ := ih n₂ (by omega) (v-k) u (!b)
        (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using ht₂)
      exact ⟨m+1, trace_advance (tri_P hd hvk) (by simpa using ht₃)⟩
    · have hkv := lt_of_not_ge hvk
      by_cases hq : u+v ≤ k
      · obtain ⟨n₃, hn₃, ht₃⟩ := trace_next
          (lens_A (k := k) (x := u) (z := (k-(v-u))/2) (by linarith) (by linarith)) ht₂
        have hp : (1-u,(k-(v-u))/2-u) = lowerPoint (1-k+v,1-u) := by
          apply Prod.ext
          · rfl
          · change (k-(v-u))/2-u = ((1-u)-(1-k+v))/2
            ring
        rw [hp] at ht₃
        obtain ⟨m, ht₄⟩ := ih n₃ (by omega) (1-k+v) (1-u) b
          (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using ht₃)
        exact ⟨m+1, trace_advance (tri_Q hd hkv hq) (by simpa using ht₄)⟩
      · have h := trace_stop (lens_stop (k := k) (x := u) (z := (k-(v-u))/2)
          (by linarith) (by linarith)) ht₂
        refine ⟨0, ?_⟩
        simpa [trace, tri_stop hd hkv (lt_of_not_ge hq)] using h.symm

lemma lens_entry {k x z : ℝ} {n : ℕ} {b : Bool} (hk : 7/10 < k) (hk' : k < 3/4)
    (hk2 : k^2 = 2*(1-k)) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h₁ : (1-x)/2 < 1+k/2-z) (h₂ : 1+k/2-z < 1-x)
    (ht : trace (lensStep k) n (x,z) = some b) : b = true := by
  obtain ⟨n₁, hn₁, ht₁⟩ := trace_next (lens_A (by linarith) (by linarith)) ht
  let X := 1-x
  let Z := z-x
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hX' : X ≤ 1 := by dsimp [X]; linarith
  have hZ : k/2 < Z := by dsimp [Z]; linarith
  have hZ' : Z < k/2+X/2 := by dsimp [Z,X]; linarith
  change trace (lensStep k) n₁ (X,Z) = some (true ^^ b) at ht₁
  by_cases hB : 2*Z ≤ X
  · have hp : (X,Z) = lowerPoint (X-2*Z,X) := by
      apply Prod.ext
      · rfl
      · change Z = (X-(X-2*Z))/2
        ring
    rw [hp] at ht₁
    have hb := lens_long (k := k) (u := X-2*Z) (v := X)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ht₁
    cases b <;> simp_all
  · by_cases hA : X ≤ Z
    · obtain ⟨n₂, hn₂, ht₂⟩ := trace_next (lens_A (lt_of_not_ge hB) hA) ht₁
      let u := 1+X-2*Z
      let v := 1-X
      have hp : (1-X,Z-X) = lowerPoint (u,v) := by
        apply Prod.ext
        · rfl
        · change Z-X = ((1-X)-(1+X-2*Z))/2
          ring
      rw [hp] at ht₂
      have hu : 1-k < u := by dsimp [u]; linarith
      have huv : u ≤ v := by dsimp [u,v]; linarith
      have hv : v ≤ 1 := by dsimp [v]; linarith
      have hs : u+v < 2-k := by dsimp [u,v]; linarith
      obtain ⟨m, ht₃⟩  := lens_lower (k := k) (by linarith) (by linarith) n₂ u v b
        (by linarith) huv hv (by linarith) (by simpa using ht₂)
      have hb := tri_entry hk hk' hk2 hu huv hv hs ht₃
      cases b <;> simp_all
    · have hb := trace_stop (lens_stop (lt_of_not_ge hB) (lt_of_not_ge hA)) ht₁
      cases b <;> simp_all

end Nagel

/- The octagonal displacement window and its Euclidean bound. -/

namespace Nagel

abbrev V := ℝ × ℝ
abbrev I := ℤ × ℤ

def turn (p : V) : V := (-p.2,p.1)
def reflectAxis (p : V) : V := (p.1,-p.2)
noncomputable def rot (k : ℝ) (p : V) : V :=
  (((1+k)*p.1-p.2)/2,(p.1+(1+k)*p.2)/2)
noncomputable def mirror (k : ℝ) (p : V) : V := rot k (reflectAxis p)

def iv (p : I) : V := (p.1,p.2)
def iturn (p : I) : I := (-p.2,p.1)
def ireflect (p : I) : I := (p.1,-p.2)

def form₁ (k : ℝ) (p : V) := (1+k)*p.1-p.2
def form₂ (k : ℝ) (p : V) := p.1+(1+k)*p.2
def form₃ (k : ℝ) (p : V) := (3+k)*p.1+p.2
def form₄ (k : ℝ) (p : V) := (3+k)*p.2-p.1
noncomputable def wide (k : ℝ) := 1+k/2
noncomputable def tall (k : ℝ) := 2+k/2

def Window (k : ℝ) (p : V) : Prop :=
  |form₁ k p| < wide k ∧ |form₂ k p| < wide k ∧
  |form₃ k p| < tall k ∧ |form₄ k p| < tall k

def WinClosed (k : ℝ) (p : V) : Prop :=
  |form₁ k p| ≤ wide k ∧ |form₂ k p| ≤ wide k ∧
  |form₃ k p| ≤ tall k ∧ |form₄ k p| ≤ tall k

def Clear (k : ℝ) (p : V) : Prop :=
  |form₁ k p| ≠ wide k ∧ |form₂ k p| ≠ wide k ∧
  |form₃ k p| ≠ tall k ∧ |form₄ k p| ≠ tall k

lemma closed_of_window {k : ℝ} {p : V} (hp : Window k p) : WinClosed k p :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

lemma window_of_clear {k : ℝ} {p : V} (hp : WinClosed k p) (hc : Clear k p) : Window k p :=
  ⟨lt_of_le_of_ne hp.1 hc.1, lt_of_le_of_ne hp.2.1 hc.2.1,
    lt_of_le_of_ne hp.2.2.1 hc.2.2.1, lt_of_le_of_ne hp.2.2.2 hc.2.2.2⟩

lemma turn_twice (p : V) : turn (turn p) = -p := by
  rcases p with ⟨x,y⟩
  simp [turn]

lemma turn_forms (k : ℝ) (p : V) :
    form₁ k (turn p) = -form₂ k p ∧ form₂ k (turn p) = form₁ k p ∧
    form₃ k (turn p) = -form₄ k p ∧ form₄ k (turn p) = form₃ k p := by
  rcases p with ⟨x,y⟩
  simp only [form₁,form₂,form₃,form₄,turn]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma mirror_forms {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    form₁ k (mirror k p) = form₂ k p ∧ form₂ k (mirror k p) = form₁ k p ∧
    form₃ k (mirror k p) = form₃ k p ∧ form₄ k (mirror k p) = -form₄ k p := by
  rcases p with ⟨x,y⟩
  simp only [form₁,form₂,form₃,form₄,mirror,rot,reflectAxis]
  constructor
  · linear_combination x/2*hk
  constructor
  · linear_combination -y/2*hk
  constructor
  · linear_combination x/2*hk
  · linear_combination -y/2*hk

lemma window_turn (k : ℝ) (p : V) : Window k (turn p) ↔ Window k p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := turn_forms k p
  unfold Window
  rw [h₁,h₂,h₃,h₄,abs_neg,abs_neg]
  tauto

lemma clear_turn (k : ℝ) (p : V) : Clear k (turn p) ↔ Clear k p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := turn_forms k p
  unfold Clear
  rw [h₁,h₂,h₃,h₄,abs_neg,abs_neg]
  tauto

lemma window_neg (k : ℝ) (p : V) : Window k (-p) ↔ Window k p := by
  rw [← turn_twice, window_turn, window_turn]

lemma window_mirror {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    Window k (mirror k p) ↔ Window k p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mirror_forms hk p
  unfold Window
  rw [h₁,h₂,h₃,h₄,abs_neg]
  tauto

lemma closed_mirror {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    WinClosed k (mirror k p) ↔ WinClosed k p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mirror_forms hk p
  unfold WinClosed
  rw [h₁,h₂,h₃,h₄,abs_neg]
  tauto

lemma clear_mirror {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    Clear k (mirror k p) ↔ Clear k p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mirror_forms hk p
  unfold Clear
  rw [h₁,h₂,h₃,h₄,abs_neg]
  tauto

lemma closed_square {k x y : ℝ} (hk : 0 < k) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    WinClosed k (x,y) := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have q₁ := mul_le_mul_of_nonneg_left hx₁ (show 0 ≤ 1+k by linarith)
  have q₂ := mul_le_mul_of_nonneg_left hx₂ (show 0 ≤ 1+k by linarith)
  have q₃ := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ 1+k by linarith)
  have q₄ := mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ 1+k by linarith)
  have q₅ := mul_le_mul_of_nonneg_left hx₁ (show 0 ≤ 3+k by linarith)
  have q₆ := mul_le_mul_of_nonneg_left hx₂ (show 0 ≤ 3+k by linarith)
  have q₇ := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ 3+k by linarith)
  have q₈ := mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ 3+k by linarith)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    simp only [form₁,form₂,form₃,form₄,wide,tall] <;> linarith

lemma turn_add (p q : V) : turn (p+q) = turn p + turn q := by
  ext <;> simp [turn, add_comm]

lemma rot_add (k : ℝ) (p q : V) : rot k (p+q) = rot k p + rot k q := by
  ext <;> simp [rot] <;> ring

lemma mirror_add (k : ℝ) (p q : V) : mirror k (p+q) = mirror k p + mirror k q := by
  ext <;> simp [mirror, reflectAxis, rot] <;> ring

lemma turn_sub (p q : V) : turn (p-q) = turn p - turn q := by
  ext <;> simp [turn] <;> ring

lemma rot_sub (k : ℝ) (p q : V) : rot k (p-q) = rot k p - rot k q := by
  ext <;> simp [rot] <;> ring

lemma mirror_sub (k : ℝ) (p q : V) : mirror k (p-q) = mirror k p - mirror k q := by
  ext <;> simp [mirror, reflectAxis, rot] <;> ring

lemma turn_rot (k : ℝ) (p : V) : turn (rot k p) = rot k (turn p) := by
  ext <;> simp [turn,rot] <;> ring

lemma mirror_rot {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    mirror k (rot k p) = reflectAxis p := by
  apply Prod.ext
  · simp only [mirror,rot,reflectAxis]
    linear_combination p.1/4*hk
  · simp only [mirror,rot,reflectAxis]
    linear_combination -p.2/4*hk

lemma mirror_twice {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    mirror k (mirror k p) = p := by
  change mirror k (rot k (reflectAxis p)) = p
  rw [mirror_rot hk]
  rcases p with ⟨x,y⟩
  simp [reflectAxis]

lemma mirror_injective {k : ℝ} (hk : k^2 = 2*(1-k)) : Function.Injective (mirror k) :=
  Function.LeftInverse.injective (mirror_twice hk)

lemma closed_rot_square {k x y : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) : WinClosed k (rot k (x,y)) := by
  apply (closed_mirror hk2 _).mp
  rw [mirror_rot hk2]
  exact closed_square hk hx (by simpa [reflectAxis] using hy)

def sqNorm (p : V) : ℝ := p.1^2+p.2^2

lemma sqNorm_turn (p : V) : sqNorm (turn p) = sqNorm p := by
  simp only [sqNorm,turn]
  ring

lemma sqNorm_rot {k : ℝ} (hk : k^2 = 2*(1-k)) (p : V) :
    sqNorm (rot k p) = sqNorm p := by
  simp only [sqNorm,rot]
  linear_combination ((p.1^2+p.2^2)/4)*hk

lemma sqNorm_convex {x y z w t : ℝ} (ht : 0 < t) (ht' : t < 1) (hneq : x ≠ z)
    (h₁ : x^2+y^2 = 1/2) (h₂ : z^2+w^2 = 1/2) :
    ((1-t)*x+t*z)^2+((1-t)*y+t*w)^2 < 1/2 := by
  have hpos : 0 < (x-z)^2+(y-w)^2 := by
    have h0 : (x-z) ≠ 0 := sub_ne_zero.mpr hneq
    positivity
  have hp : 0 < t*(1-t)*((x-z)^2+(y-w)^2) :=
    mul_pos (mul_pos ht (sub_pos.mpr ht')) hpos
  have eq : ((1-t)*x+t*z)^2+((1-t)*y+t*w)^2 =
      (1-t)*(x^2+y^2)+t*(z^2+w^2)-t*(1-t)*((x-z)^2+(y-w)^2) := by ring
  rw [eq,h₁,h₂]
  linarith

lemma norm_cap {k x y : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    (hx : 1/2 < x) (hw : Window k (x,y)) : x^2+y^2 < 1/2 := by
  have hlow := (abs_lt.mp hw.1).2
  have hupp := (abs_lt.mp hw.2.2.1).2
  simp only [form₁,form₃,wide,tall] at hlow hupp
  let t := (x-1/2)/(k/4)
  have hd : 0 < k/4 := by linarith
  have ht : 0 < t := div_pos (by linarith) hd
  have hxe : x = (1-t)*(1/2)+t*((2+k)/4) := by
    dsimp [t]
    field_simp
    ring
  have ht' : t < 1 := (div_lt_iff₀ hd).mpr (by
    by_contra! he
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 4+2*k by linarith)
    nlinarith [hk2])
  have hp : t*k = 4*x-2 := by
    dsimp [t]
    field_simp
    ring
  have htk : t*k^2 = 2*t*(1-k) := by rw [hk2]; ring
  have hl : (1-t)*(-1/2)+t*(-k/4) < y := by
    have eq : (1-t)*(-1/2)+t*(-k/4) = (1+k)*x-(1+k/2) := by
      rw [hxe]
      linear_combination -(t/4)*hk2
    rw [eq]
    linarith
  have hh : y < (1-t)*(1/2)+t*(-k/4) := by
    have eq : (1-t)*(1/2)+t*(-k/4) = 2+k/2-(3+k)*x := by
      rw [hxe]
      linear_combination (t/4)*hk2
    rw [eq]
    linarith
  have hend : ((2+k)/4)^2+(-k/4)^2 = 1/2 := by linear_combination hk2/8
  have h₁ := sqNorm_convex (x := 1/2) (y := -1/2) (z := (2+k)/4)
    (w := -k/4) ht ht' (by linarith) (by norm_num) hend
  have h₂ := sqNorm_convex (x := 1/2) (y := 1/2) (z := (2+k)/4)
    (w := -k/4) ht ht' (by linarith) (by norm_num) hend
  rw [← hxe] at h₁ h₂
  by_cases hy : 0 ≤ y
  · have h := mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ ((1-t)*(1/2)+t*(-k/4))+y by linarith)
    nlinarith only [h,h₂]
  · have h := mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ -((1-t)*(-1/2)+t*(-k/4))-y by linarith)
    nlinarith only [h,h₁]

lemma norm_window {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    {p : V} (hw : Window k p) : sqNorm p < 1/2 := by
  rcases p with ⟨x,y⟩
  by_cases hx : 1/2 < x
  · exact norm_cap hk hk2 hx hw
  by_cases hy : 1/2 < -y
  · have ht := norm_cap hk hk2 hy ((window_turn k (x,y)).mpr hw)
    simpa [sqNorm,turn,add_comm] using ht
  by_cases hx' : 1/2 < -x
  · have ht := norm_cap hk hk2 hx' ((window_neg k (x,y)).mpr hw)
    simpa [sqNorm] using ht
  by_cases hy' : 1/2 < y
  · have hw' : Window k (y,-x) := by
      simpa [turn] using ((window_neg k (turn (x,y))).mpr ((window_turn k (x,y)).mpr hw))
    have ht := norm_cap hk hk2 hy' hw'
    simpa [sqNorm,add_comm] using ht
  have xb : x^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) (show 0 ≤ 1/2+x by linarith)]
  have yb : y^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-y by linarith) (show 0 ≤ 1/2+y by linarith)]
  change x^2+y^2 < 1/2
  by_contra! hc
  have hxe : x^2 = 1/4 := by linarith
  have hye : y^2 = 1/4 := by linarith
  have xends : x = 1/2 ∨ x = -1/2 := by
    exact (mul_eq_zero.mp (show (x-1/2)*(x+1/2)=0 by nlinarith)).imp
      (by intro h; linarith) (by intro h; linarith)
  have yends : y = 1/2 ∨ y = -1/2 := by
    exact (mul_eq_zero.mp (show (y-1/2)*(y+1/2)=0 by nlinarith)).imp
      (by intro h; linarith) (by intro h; linarith)
  obtain ⟨h₁,h₂⟩ := hw
  have h₁' := abs_lt.mp h₁
  have h₂' := abs_lt.mp h₂.1
  rcases xends with rfl|rfl <;> rcases yends with rfl|rfl <;>
    simp only [form₁,form₂,wide] at h₁' h₂' <;> rcases h₁' with ⟨_,_⟩ <;>
    rcases h₂' with ⟨_,_⟩ <;> linarith

end Nagel

/- Coordinates of the overlap of the octagon with its unit translate. -/

namespace Nagel

noncomputable def lensPoint (k : ℝ) (x z : ℝ) : V :=
  ((2-k+k*x+2*(1-k)*z)/4,(k+(2-k)*x-2*z)/4)

noncomputable def lensCoords (k : ℝ) (p : V) : V :=
  (form₃ k p - wide k,(form₁ k p-k/2)/k)

lemma kwide {k : ℝ} (hk2 : k^2 = 2*(1-k)) : k * wide k = 1 := by
  simp only [wide]
  linear_combination hk2/2

lemma lens_forms {k x z : ℝ} (hk2 : k^2 = 2*(1-k)) :
    form₁ k (lensPoint k x z) = k/2+k*z ∧
    form₂ k (lensPoint k x z) = 1-k/2+k*x-k*z ∧
    form₃ k (lensPoint k x z) = wide k+x ∧
    form₄ k (lensPoint k x z) = k/2+x-2*z := by
  simp only [lensPoint,form₁,form₂,form₃,form₄,wide]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (x/4-z/2-1/4)*hk2
  · linear_combination ((1-x)/4)*hk2
  · linear_combination (x/4-1/4-z/2)*hk2
  · linear_combination (1/4-x/4)*hk2

lemma coords_point {k x z : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) :
    lensCoords k (lensPoint k x z) = (x,z) := by
  obtain ⟨h₁,_,h₃,_⟩ := lens_forms (x := x) (z := z) hk2
  apply Prod.ext
  · change form₃ k (lensPoint k x z)-wide k=x
    rw [h₃]
    ring
  · change (form₁ k (lensPoint k x z)-k/2)/k=z
    rw [h₁]
    apply (div_eq_iff (ne_of_gt hk)).mpr
    ring

lemma coords_injective {k : ℝ} (hk : 0 < k) : Function.Injective (lensCoords k) := by
  intro p q he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change form₃ k p - wide k = form₃ k q - wide k at h₁
  change (form₁ k p-k/2)/k = (form₁ k q-k/2)/k at h₂
  have h₂' := (div_left_inj' (ne_of_gt hk)).mp h₂
  simp only [form₁,form₃] at h₁ h₂'
  have h : (4+2*k)*(p.1-q.1) = 0 := by linarith
  have hx := (mul_eq_zero.mp h).resolve_left (by linarith)
  apply Prod.ext <;> linarith

lemma point_coords {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) (p : V) :
    lensPoint k (lensCoords k p).1 (lensCoords k p).2 = p := by
  apply coords_injective hk
  rw [coords_point hk hk2]

lemma closed_lens {k x z : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    (h₁ : 0 ≤ x) (h₂ : x ≤ 1) (h₃ : 0 ≤ z) (h₄ : z ≤ wide k) :
    WinClosed k (lensPoint k x z) ∧ WinClosed k (lensPoint k x z-(1,0)) := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := lens_forms (x := x) (z := z) hk2
  have hs : 0 ≤ k*x := mul_nonneg hk.le h₁
  have hs' : k*x ≤ k := by simpa using mul_le_mul_of_nonneg_left h₂ hk.le
  have ht : 0 ≤ k*z := mul_nonneg hk.le h₃
  have ht' : k*z ≤ 1 := (mul_le_mul_of_nonneg_left h₄ hk.le).trans_eq (kwide hk2)
  have q₁ : form₁ k (lensPoint k x z-(1,0)) = form₁ k (lensPoint k x z)-(1+k) := by
    simp [form₁]; ring
  have q₂ : form₂ k (lensPoint k x z-(1,0)) = form₂ k (lensPoint k x z)-1 := by
    simp [form₂]; ring
  have q₃ : form₃ k (lensPoint k x z-(1,0)) = form₃ k (lensPoint k x z)-(3+k) := by
    simp [form₃]; ring
  have q₄ : form₄ k (lensPoint k x z-(1,0)) = form₄ k (lensPoint k x z)+1 := by
    simp [form₄]; ring
  simp only [WinClosed,q₁,q₂,q₃,q₄,e₁,e₂,e₃,e₄,abs_le,wide,tall] at *
  exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

lemma open_lens {k x z : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    (h₁ : Window k (lensPoint k x z)) (h₂ : Window k (lensPoint k x z-(1,0))) :
    0 < x ∧ x < 1 ∧ 0 < z ∧ z < wide k := by
  obtain ⟨e₁,_,e₃,_⟩ := lens_forms (x := x) (z := z) hk2
  have q₁ : form₁ k (lensPoint k x z-(1,0)) = form₁ k (lensPoint k x z)-(1+k) := by
    simp [form₁]; ring
  have q₃ : form₃ k (lensPoint k x z-(1,0)) = form₃ k (lensPoint k x z)-(3+k) := by
    simp [form₃]; ring
  have e₁' := abs_lt.mp h₁.1
  have e₃' := abs_lt.mp h₁.2.2.1
  have q₁' := abs_lt.mp h₂.1
  have q₃' := abs_lt.mp h₂.2.2.1
  rw [q₁,e₁] at q₁'
  rw [q₃,e₃] at q₃'
  rw [e₁] at e₁'
  rw [e₃] at e₃'
  simp only [wide,tall] at e₁' e₃' q₁' q₃'
  have hw := kwide hk2
  refine ⟨?_,?_,?_,?_⟩
  · linarith [q₃'.1]
  · linarith [e₃'.2]
  · by_contra! hz
    have hm := mul_nonpos_of_nonneg_of_nonpos hk.le hz
    linarith [q₁'.1]
  · by_contra! hz
    have hm := mul_le_mul_of_nonneg_left hz hk.le
    linarith [e₁'.2]

lemma lens_central {k x z : ℝ} (hk2 : k^2 = 2*(1-k)) :
    (1,0)-lensPoint k x z = lensPoint k (1-x) (wide k-z) := by
  apply Prod.ext
  · simp [lensPoint,wide]
    linear_combination hk2/4
  · simp [lensPoint,wide]
    ring

lemma lens_move_A {k x z : ℝ} (hk2 : k^2 = 2*(1-k)) :
    -mirror k (lensPoint k x z-(1,0)) = lensPoint k (1-x) (z-x) := by
  apply Prod.ext
  · simp [mirror,rot,reflectAxis,lensPoint]
    linear_combination (1/8-x/8+z/4)*hk2
  · simp [mirror,rot,reflectAxis,lensPoint]
    linear_combination (1-x)/8*hk2

lemma lens_move_B {k x z : ℝ} (hk2 : k^2 = 2*(1-k)) :
    turn (mirror k (lensPoint k x z-(1,0))) = lensPoint k (x-2*z) (wide k-z) := by
  apply Prod.ext
  · simp [mirror,rot,reflectAxis,lensPoint,wide,turn]
    linear_combination (3-x)/8*hk2
  · simp [mirror,rot,reflectAxis,lensPoint,wide,turn]
    linear_combination (-1/8+x/8-z/4)*hk2

lemma coords_neg_fst {k x z : ℝ} (hk2 : k^2 = 2*(1-k)) :
    (lensCoords k (-lensPoint k x z)).1 = -2*wide k-x := by
  have e := (lens_forms (x := x) (z := z) hk2).2.2.1
  have hn : form₃ k (-lensPoint k x z) = - form₃ k (lensPoint k x z) := by
    simp [form₃]; ring
  change form₃ k (-lensPoint k x z) - wide k = _
  rw [hn,e]
  ring

end Nagel

/- Symmetries and possible moves for displacements away from the boundary. -/

namespace Nagel

def Regular (k : ℝ) (p : V) : Prop :=
  ∀ a b : I, Clear k (p + iv a + rot k (iv b))

lemma iv_add (a b : I) : iv (a+b) = iv a + iv b := by
  apply Prod.ext <;> simp [iv]

lemma iv_zero : iv (0 : I) = 0 := by
  apply Prod.ext <;> simp [iv]

lemma iv_neg (a : I) : iv (-a) = -iv a := by
  apply Prod.ext <;> simp [iv]

lemma rot_zero (k : ℝ) : rot k 0 = 0 := by
  apply Prod.ext <;> simp [rot]

lemma rot_neg (k : ℝ) (p : V) : rot k (-p) = - rot k p := by
  apply Prod.ext <;> simp [rot] <;> ring

lemma turn_iv (a : I) : turn (iv a) = iv (iturn a) := by
  apply Prod.ext <;> simp [iv,iturn,turn]

lemma reflect_iv (a : I) : reflectAxis (iv a) = iv (ireflect a) := by
  apply Prod.ext <;> simp [iv,ireflect,reflectAxis]

lemma iturn_surj : Function.Surjective iturn := by
  rintro ⟨a,b⟩
  exact ⟨(b,-a), by simp [iturn]⟩

lemma ireflect_surj : Function.Surjective ireflect := by
  rintro ⟨a,b⟩
  exact ⟨(a,-b), by simp [ireflect]⟩

lemma regular_clear {k : ℝ} {p : V} (hp : Regular k p) : Clear k p := by
  simpa [iv_zero,rot_zero] using hp 0 0

lemma regular_translate {k : ℝ} {p : V} (hp : Regular k p) (a b : I) :
    Regular k (p+iv a+rot k (iv b)) := by
  intro c d
  have he : p+iv a+rot k (iv b)+iv c+rot k (iv d) = p+iv (a+c)+rot k (iv (b+d)) := by
    rw [iv_add,iv_add,rot_add]
    abel
  rw [he]
  exact hp _ _

lemma regular_subA {k : ℝ} {p : V} (hp : Regular k p) (a : I) : Regular k (p-iv a) := by
  simpa [iv_neg, iv_zero, rot_zero, sub_eq_add_neg] using regular_translate hp (-a) 0

lemma regular_subB {k : ℝ} {p : V} (hp : Regular k p) (b : I) : Regular k (p-rot k (iv b)) := by
  simpa [iv_neg, iv_zero, rot_neg, sub_eq_add_neg] using regular_translate hp 0 (-b)

lemma regular_turn {k : ℝ} {p : V} (hp : Regular k p) : Regular k (turn p) := by
  intro a b
  obtain ⟨a₀,rfl⟩ := iturn_surj a
  obtain ⟨b₀,rfl⟩ := iturn_surj b
  rw [← turn_iv,← turn_iv,← turn_rot,← turn_add,← turn_add,clear_turn]
  exact hp _ _

lemma regular_mirror {k : ℝ} (hk2 : k^2 = 2*(1-k)) {p : V} (hp : Regular k p) :
    Regular k (mirror k p) := by
  intro a b
  obtain ⟨a₀,rfl⟩ := ireflect_surj a
  obtain ⟨b₀,rfl⟩ := ireflect_surj b
  have he : mirror k p+iv (ireflect a₀)+rot k (iv (ireflect b₀)) =
      mirror k (p+iv b₀+rot k (iv a₀)) := by
    rw [mirror_add,mirror_add,mirror_rot hk2,reflect_iv]
    rw [show mirror k (iv b₀) = rot k (iv (ireflect b₀)) by rw [← reflect_iv]; rfl]
    abel
  exact he ▸ (clear_mirror hk2 _).mpr (hp _ _)

lemma regular_neg {k : ℝ} {p : V} (hp : Regular k p) : Regular k (-p) := by
  rw [← turn_twice]
  exact regular_turn (regular_turn hp)

def Axis (p : V) : Prop :=
  p=(1,0) ∨ p=(0,1) ∨ p=(-1,0) ∨ p=(0,-1)

lemma axis_iv {p : V} (hp : Axis p) : ∃ a : I, iv a=p := by
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨(1,0), by norm_num [iv]⟩
  · exact ⟨(0,1), by norm_num [iv]⟩
  · exact ⟨(-1,0), by norm_num [iv]⟩
  · exact ⟨(0,-1), by norm_num [iv]⟩

lemma axis_turn {p : V} (hp : Axis p) : Axis (turn p) := by
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num [Axis,turn]

lemma axis_reflect {p : V} (hp : Axis p) : Axis (reflectAxis p) := by
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num [Axis,reflectAxis]

lemma axis_neg {p : V} (hp : Axis p) : Axis (-p) := by
  rw [← turn_twice]
  exact axis_turn (axis_turn hp)

def Alt (k : ℝ) (c : Bool) (p q : V) : Prop :=
  Window k p ∧ Window k q ∧ ∃ e, Axis e ∧ q = p - (if c then rot k e else e)

lemma alt_turn_fwd {k : ℝ} {c : Bool} {p q : V} (h : Alt k c p q) :
    Alt k c (turn p) (turn q) := by
  obtain ⟨hp,hq,e,he,rfl⟩ := h
  refine ⟨(window_turn _ _).mpr hp,(window_turn _ _).mpr hq,turn e,axis_turn he,?_⟩
  cases c <;> simp [turn_sub,turn_rot]

lemma turn_four (p : V) : turn (turn (turn (turn p))) = p := by
  rw [turn_twice,turn_twice,neg_neg]

lemma alt_turn {k : ℝ} {c : Bool} {p q : V} :
    Alt k c (turn p) (turn q) ↔ Alt k c p q := by
  refine ⟨?_,alt_turn_fwd⟩
  intro h
  have hh := alt_turn_fwd (alt_turn_fwd (alt_turn_fwd h))
  simpa only [turn_four] using hh

lemma alt_mirror_fwd {k : ℝ} (hk2 : k^2 = 2*(1-k)) {c : Bool} {p q : V}
    (h : Alt k c p q) : Alt k (!c) (mirror k p) (mirror k q) := by
  obtain ⟨hp,hq,e,he,rfl⟩ := h
  refine ⟨(window_mirror hk2 _).mpr hp,(window_mirror hk2 _).mpr hq,reflectAxis e,axis_reflect he,?_⟩
  cases c
  · change mirror k (p-e) = mirror k p - mirror k e
    exact mirror_sub k p e
  · change mirror k (p-rot k e) = mirror k p - reflectAxis e
    rw [mirror_sub, mirror_rot hk2]

lemma alt_mirror {k : ℝ} (hk2 : k^2 = 2*(1-k)) {c : Bool} {p q : V} :
    Alt k (!c) (mirror k p) (mirror k q) ↔ Alt k c p q := by
  refine ⟨?_,alt_mirror_fwd hk2⟩
  intro h
  simpa only [Bool.not_not,mirror_twice hk2] using alt_mirror_fwd hk2 h

lemma alt_neg {k : ℝ} {c : Bool} {p q : V} : Alt k c (-p) (-q) ↔ Alt k c p q := by
  rw [← turn_twice p,← turn_twice q,alt_turn,alt_turn]

lemma alt_regular {k : ℝ} {c : Bool} {p q : V} (hp : Regular k p) (h : Alt k c p q) :
    Regular k q := by
  obtain ⟨_,_,e,he,rfl⟩ := h
  obtain ⟨a,rfl⟩ := axis_iv he
  cases c
  · exact regular_subA hp a
  · exact regular_subB hp a

lemma alt_symm {k : ℝ} {c : Bool} {p q : V} (h : Alt k c p q) : Alt k c q p := by
  obtain ⟨hp,hq,e,he,rfl⟩ := h
  refine ⟨hq,hp,-e,axis_neg he,?_⟩
  cases c <;> simp [rot_neg,sub_eq_add_neg]

lemma short_difference {p q : V} (hp : sqNorm p < 1/2) (hq : sqNorm q < 1/2) :
    sqNorm (p-q) < 2 := by
  change p.1^2+p.2^2 < 1/2 at hp
  change q.1^2+q.2^2 < 1/2 at hq
  simp only [sqNorm,Prod.fst_sub,Prod.snd_sub]
  nlinarith only [hp,hq,sq_nonneg (p.1+q.1),sq_nonneg (p.2+q.2)]

lemma axis_separation {e d : V} (he : Axis e) (hd : Axis d) (hne : e ≠ d) :
    2 ≤ sqNorm (e-d) := by
  rcases he with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;>
    first | contradiction | norm_num [sqNorm]

lemma alt_unique {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) {c : Bool} {p q q' : V}
    (h : Alt k c p q) (h' : Alt k c p q') : q=q' := by
  obtain ⟨_,hq,e,he,rfl⟩ := h
  obtain ⟨_,hq',d,hd,rfl⟩ := h'
  by_contra hne
  have hed : d ≠ e := by intro h; subst d; exact hne rfl
  have hsep := axis_separation hd he hed
  have hs := short_difference (norm_window hk hk2 hq) (norm_window hk hk2 hq')
  cases c
  · change sqNorm ((p-e)-(p-d)) < 2 at hs
    have heq : (p-e)-(p-d) = d-e := by abel
    exact (not_lt_of_ge hsep) (by simpa only [heq] using hs)
  · change sqNorm ((p-rot k e)-(p-rot k d)) < 2 at hs
    have heq : (p-rot k e)-(p-rot k d) = rot k (d-e) := by rw [rot_sub]; abel
    exact (not_lt_of_ge hsep) (by simpa only [heq,sqNorm_rot hk2] using hs)

inductive Chain (k : ℝ) : Bool → V → ℕ → Prop
  | stop {c p} : (∀ q, ¬ Alt k c p q) → Chain k c p 0
  | next {c p q n} : Alt k c p q → Chain k (!c) q n → Chain k c p (n+1)

lemma turn_surj : Function.Surjective turn := by
  intro p
  exact ⟨turn (turn (turn p)),turn_four p⟩

lemma chain_turn {k : ℝ} {c : Bool} {p : V} {n : ℕ} (h : Chain k c p n) :
    Chain k c (turn p) n := by
  induction h with
  | stop hs =>
    apply Chain.stop
    intro q hq
    obtain ⟨q₀,rfl⟩ := turn_surj q
    exact hs _ (alt_turn.mp hq)
  | next h _ ih => exact Chain.next (alt_turn.mpr h) ih

lemma chain_neg {k : ℝ} {c : Bool} {p : V} {n : ℕ} (h : Chain k c p n) :
    Chain k c (-p) n := by
  simpa only [turn_twice] using chain_turn (chain_turn h)

lemma chain_mirror {k : ℝ} (hk2 : k^2 = 2*(1-k)) {c : Bool} {p : V} {n : ℕ}
    (h : Chain k c p n) : Chain k (!c) (mirror k p) n := by
  induction h with
  | stop hs =>
    apply Chain.stop
    intro q hq
    exact hs _ (by simpa only [Bool.not_not,mirror_twice hk2] using alt_mirror_fwd hk2 hq)
  | next h _ ih => exact Chain.next ((alt_mirror hk2).mpr h) ih

end Nagel

/- The passage from geometric paths to the normalized finite traces. -/

namespace Nagel

def Canon (k : ℝ) (p : V) : Prop := Window k p ∧ Window k (p-(1,0))

lemma regular_one {k : ℝ} {p : V} (hr : Regular k p) : Regular k (p-(1,0)) := by
  simpa [iv] using regular_subA hr ((1,0) : I)

lemma canon_transform {k : ℝ} {q d : V} (F : V → V)
    (hW : ∀ p, Window k (F p) ↔ Window k p)
    (hsub : F (q-d) = F q-(1,0)) :
    Canon k (F q) ↔ Window k q ∧ Window k (q-d) := by
  unfold Canon
  rw [← hsub, hW, hW]

lemma canon_mirror_x {k : ℝ} (hk2 : k^2 = 2*(1-k)) (q : V) :
    Canon k (mirror k q) ↔ Window k q ∧ Window k (q-rot k (1,0)) := by
  apply canon_transform _ (window_mirror hk2)
  rw [mirror_sub,mirror_rot hk2]
  simp [reflectAxis]

lemma canon_mirror_nx {k : ℝ} (hk2 : k^2 = 2*(1-k)) (q : V) :
    Canon k (-mirror k q) ↔ Window k q ∧ Window k (q-rot k (-1,0)) := by
  apply canon_transform (fun p => -mirror k p)
    (fun p => (window_neg k _).trans (window_mirror hk2 p))
  change -mirror k (q-rot k (-1,0)) = -mirror k q-(1,0)
  rw [mirror_sub,mirror_rot hk2]
  apply Prod.ext <;> simp [reflectAxis] <;> ring

lemma canon_mirror_y {k : ℝ} (hk2 : k^2 = 2*(1-k)) (q : V) :
    Canon k (turn (mirror k q)) ↔ Window k q ∧ Window k (q-rot k (0,1)) := by
  apply canon_transform (fun p => turn (mirror k p))
    (fun p => (window_turn k _).trans (window_mirror hk2 p))
  change turn (mirror k (q-rot k (0,1))) = turn (mirror k q)-(1,0)
  rw [mirror_sub,turn_sub,mirror_rot hk2]
  simp [reflectAxis,turn]

lemma canon_mirror_ny {k : ℝ} (hk2 : k^2 = 2*(1-k)) (q : V) :
    Canon k (-turn (mirror k q)) ↔ Window k q ∧ Window k (q-rot k (0,-1)) := by
  apply canon_transform (fun p => -turn (mirror k p))
    (fun p => (window_neg k _).trans ((window_turn k _).trans (window_mirror hk2 p)))
  change -turn (mirror k (q-rot k (0,-1))) = -turn (mirror k q)-(1,0)
  rw [mirror_sub,turn_sub,mirror_rot hk2]
  apply Prod.ext <;> simp [reflectAxis,turn] <;> ring

lemma canon_box {k x z : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    (hr : Regular k (lensPoint k x z)) :
    Canon k (lensPoint k x z) ↔ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ z ∧ z ≤ wide k := by
  constructor
  · intro hw
    obtain ⟨hx,hx',hz,hz'⟩ := open_lens hk hk2 hw.1 hw.2
    exact ⟨hx.le,hx'.le,hz.le,hz'.le⟩
  · rintro ⟨hx,hx',hz,hz'⟩
    obtain ⟨hp,hq⟩ := closed_lens hk hk2 hx hx' hz hz'
    exact ⟨window_of_clear hp (regular_clear hr),
      window_of_clear hq (regular_clear (regular_one hr))⟩

lemma canonical_fst_pos {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) {q : V}
    (hq : Canon k q) : 0 < (lensCoords k q).1 := by
  have he := point_coords hk hk2 q
  exact (open_lens hk hk2 (by rw [he]; exact hq.1) (by rw [he]; exact hq.2)).1

lemma lens_links {k x z : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    (hc : Canon k (lensPoint k x z)) (hr : Regular k (lensPoint k x z)) (r : V) :
    let q := lensPoint k x z-(1,0)
    Alt k true q r ↔
      (x ≤ z ∧ r = q-rot k (-1,0)) ∨ (2*z ≤ x ∧ r = q-rot k (0,1)) := by
  let q := lensPoint k x z-(1,0)
  change Alt k true q r ↔ _
  obtain ⟨hx,hx',hz,hz'⟩ := open_lens hk hk2 hc.1 hc.2
  have hrq : Regular k q := regular_one hr
  have hA : -mirror k q = lensPoint k (1-x) (z-x) := lens_move_A hk2
  have hB : turn (mirror k q) = lensPoint k (x-2*z) (wide k-z) := lens_move_B hk2
  have hAreg : Regular k (lensPoint k (1-x) (z-x)) := by
    rw [← hA]
    exact regular_neg (regular_mirror hk2 hrq)
  have hBreg : Regular k (lensPoint k (x-2*z) (wide k-z)) := by
    rw [← hB]
    exact regular_turn (regular_mirror hk2 hrq)
  have eqA : Window k q ∧ Window k (q-rot k (-1,0)) ↔ x ≤ z := by
    rw [← canon_mirror_nx hk2, hA, canon_box hk hk2 hAreg]
    constructor
    · rintro ⟨_,_,h,_⟩
      linarith
    · intro h
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have eqB : Window k q ∧ Window k (q-rot k (0,1)) ↔ 2*z ≤ x := by
    rw [← canon_mirror_y hk2, hB, canon_box hk hk2 hBreg]
    constructor
    · rintro ⟨h,_,_,_⟩
      linarith
    · intro h
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have noA : ¬ Canon k (mirror k q) := by
    intro h
    have he : mirror k q = -lensPoint k (1-x) (z-x) := by rw [← hA,neg_neg]
    have hp := canonical_fst_pos hk hk2 h
    rw [he,coords_neg_fst hk2] at hp
    simp only [wide] at hp
    linarith
  have noB : ¬ Canon k (-turn (mirror k q)) := by
    intro h
    have hp := canonical_fst_pos hk hk2 h
    rw [hB,coords_neg_fst hk2] at hp
    linarith
  constructor
  · rintro ⟨pW,rW,e,he,rfl⟩
    change Window k (q-rot k e) at rW
    rcases he with rfl|rfl|rfl|rfl
    · exact (noA ((canon_mirror_x hk2 _).mpr ⟨pW,rW⟩)).elim
    · exact Or.inr ⟨eqB.mp ⟨pW,rW⟩,rfl⟩
    · exact Or.inl ⟨eqA.mp ⟨pW,rW⟩,rfl⟩
    · exact (noB ((canon_mirror_ny hk2 _).mpr ⟨pW,rW⟩)).elim
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨(eqA.mpr h).1,(eqA.mpr h).2,(-1,0),by simp [Axis],rfl⟩
    · exact ⟨(eqB.mpr h).1,(eqB.mpr h).2,(0,1),by simp [Axis],rfl⟩

def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

lemma oddBit_succ (n : ℕ) : oddBit (n+1) = !oddBit n := by
  unfold oddBit
  by_cases h : n % 2 = 1
  · have h' : (n+1)%2 ≠ 1 := by omega
    simp [h,h']
  · have h' : (n+1)%2 = 1 := by omega
    simp [h,h']

lemma geometry_trace {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) :
    ∀ n x z, Canon k (lensPoint k x z) → Regular k (lensPoint k x z) →
    Chain k true (lensPoint k x z-(1,0)) n →
    trace (lensStep k) n (x,z) = some (oddBit n) := by
  intro n
  induction n with
  | zero =>
    intro x z hc hr hh
    cases hh with
    | stop hs =>
      have hA : ¬ x ≤ z := fun h => hs _ ((lens_links hk hk2 hc hr _).mpr (Or.inl ⟨h,rfl⟩))
      have hB : ¬ 2*z ≤ x := fun h => hs _ ((lens_links hk hk2 hc hr _).mpr (Or.inr ⟨h,rfl⟩))
      simp [trace,oddBit,lens_stop (lt_of_not_ge hB) (lt_of_not_ge hA)]
  | succ n ih =>
    intro x z hc hr hh
    let q := lensPoint k x z-(1,0)
    change Chain k true q (n+1) at hh
    cases hh with
    | @next _ _ r _ ha ht =>
      have hqreg : Regular k q := regular_one hr
      obtain ⟨hx,_,_,_⟩ := open_lens hk hk2 hc.1 hc.2
      have hmove := (lens_links hk hk2 hc hr r).mp ha
      rcases hmove with ⟨hA,hrA⟩|⟨hB,hrB⟩
      · have hv : -mirror k q = lensPoint k (1-x) (z-x) := lens_move_A hk2
        have nc : Canon k (lensPoint k (1-x) (z-x)) := by
          rw [← hv]
          exact (canon_mirror_nx hk2 q).mpr ⟨ha.1,hrA ▸ ha.2.1⟩
        have nr : Regular k (lensPoint k (1-x) (z-x)) := by
          rw [← hv]
          exact regular_neg (regular_mirror hk2 hqreg)
        have ht' := chain_neg (chain_mirror hk2 ht)
        have he : -mirror k r = lensPoint k (1-x) (z-x)-(1,0) := by
          rw [← hv,hrA,mirror_sub,mirror_rot hk2]
          apply Prod.ext <;> simp [reflectAxis] <;> ring
        rw [he] at ht'
        exact trace_advance (lens_A (by linarith) hA)
          (by simpa [oddBit_succ] using ih _ _ nc nr ht')
      · have hv : turn (mirror k q) = lensPoint k (x-2*z) (wide k-z) := lens_move_B hk2
        have nc : Canon k (lensPoint k (x-2*z) (wide k-z)) := by
          rw [← hv]
          exact (canon_mirror_y hk2 q).mpr ⟨ha.1,hrB ▸ ha.2.1⟩
        have nr : Regular k (lensPoint k (x-2*z) (wide k-z)) := by
          rw [← hv]
          exact regular_turn (regular_mirror hk2 hqreg)
        have ht' := chain_turn (chain_mirror hk2 ht)
        have he : turn (mirror k r) = lensPoint k (x-2*z) (wide k-z)-(1,0) := by
          rw [← hv,hrB,mirror_sub,turn_sub,mirror_rot hk2]
          simp [reflectAxis,turn,q]
        rw [he] at ht'
        exact trace_advance (lens_B hB)
          (by simpa [oddBit_succ,wide] using ih _ _ nc nr ht')

lemma first_axis_even {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4)
    (hk2 : k^2 = 2*(1-k)) {p : V} {n : ℕ}
    (hc : Canon k p) (hr : Regular k p) (hs : ∀ q, ¬ Alt k true p q)
    (ht : Chain k true (p-(1,0)) n) : (n+1)%2 = 0 := by
  have hk₀ : 0 < k := by linarith
  let x := (lensCoords k p).1
  let z := (lensCoords k p).2
  have he : lensPoint k x z = p := point_coords hk₀ hk2 p
  rw [← he] at hc hr hs ht
  have hc' : Canon k (lensPoint k (1-x) (wide k-z)) := by
    rw [← lens_central hk2]
    have heq : (1,0)-lensPoint k x z = -(lensPoint k x z-(1,0)) := by abel
    have heq' : (1,0)-lensPoint k x z-(1,0) = -lensPoint k x z := by abel
    exact ⟨heq ▸ (window_neg k _).mpr hc.2,heq' ▸ (window_neg k _).mpr hc.1⟩
  have hr' : Regular k (lensPoint k (1-x) (wide k-z)) := by
    rw [← lens_central hk2]
    have heq : (1,0)-lensPoint k x z = -(lensPoint k x z-(1,0)) := by abel
    rw [heq]
    exact regular_neg (regular_one hr)
  have hnq (q : V) : ¬ Alt k true (lensPoint k (1-x) (wide k-z)-(1,0)) q := by
    rw [← lens_central hk2,show (1,0)-lensPoint k x z-(1,0) = -lensPoint k x z by abel]
    intro h
    exact hs (-q) (by simpa using (alt_neg.mpr h))
  have hA : ¬ 1-x ≤ wide k-z := fun h =>
    hnq _ ((lens_links hk₀ hk2 hc' hr' _).mpr (Or.inl ⟨h,rfl⟩))
  have hB : ¬ 2*(wide k-z) ≤ 1-x := fun h =>
    hnq _ ((lens_links hk₀ hk2 hc' hr' _).mpr (Or.inr ⟨h,rfl⟩))
  obtain ⟨hx,hx',_,_⟩ := open_lens hk₀ hk2 hc.1 hc.2
  have hb := lens_entry hk hk' hk2 hx.le hx'.le (by simp only [wide] at hB; linarith)
    (by simpa only [wide,not_le] using hA)
    (geometry_trace hk₀ hk2 n x z hc hr ht)
  have hn : n%2=1 := by simpa [oddBit] using hb
  omega

lemma no_alt_turn {k : ℝ} {c : Bool} {p : V} (h : ∀ q, ¬ Alt k c p q) :
    ∀ q, ¬ Alt k c (turn p) q := by
  intro q
  obtain ⟨q₀,rfl⟩ := turn_surj q
  exact fun hq => h _ (alt_turn.mp hq)

lemma no_alt_mirror {k : ℝ} (hk2 : k^2 = 2*(1-k)) {c : Bool} {p : V}
    (h : ∀ q, ¬ Alt k c p q) : ∀ q, ¬ Alt k (!c) (mirror k p) q := by
  intro q hq
  exact h _ (by simpa only [Bool.not_not,mirror_twice hk2] using alt_mirror_fwd hk2 hq)

lemma frame_even {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) (hk2 : k^2 = 2*(1-k)) :
    ∀ m (p e : V) n, (turn^[m]) e = (1,0) →
    Window k p → Window k (p-e) → Regular k p → (∀ q, ¬ Alt k true p q) →
    Chain k true (p-e) n → (n+1)%2=0 := by
  intro m
  induction m with
  | zero =>
    intro p e n he hp hpe hr hs ht
    change e=(1,0) at he
    subst e
    exact first_axis_even hk hk' hk2 ⟨hp,hpe⟩ hr hs ht
  | succ m ih =>
    intro p e n he hp hpe hr hs ht
    rw [Function.iterate_succ_apply] at he
    exact ih (turn p) (turn e) n he ((window_turn _ _).mpr hp)
      (by simpa only [← turn_sub] using (window_turn _ _).mpr hpe)
      (regular_turn hr) (no_alt_turn hs) (by simpa only [← turn_sub] using chain_turn ht)

lemma any_axis_even {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) (hk2 : k^2 = 2*(1-k))
    {p e : V} {n : ℕ} (he : Axis e) (hp : Window k p) (hpe : Window k (p-e))
    (hr : Regular k p) (hs : ∀ q, ¬ Alt k true p q) (ht : Chain k true (p-e) n) :
    (n+1)%2=0 := by
  have hm : ∃ m : ℕ, (turn^[m]) e=(1,0) := by
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨3,by norm_num [Function.iterate_succ_apply,turn]⟩
    · exact ⟨2,by norm_num [Function.iterate_succ_apply,turn]⟩
    · exact ⟨1,by norm_num [Function.iterate_succ_apply,turn]⟩
  obtain ⟨m,hm⟩ := hm
  exact frame_even hk hk' hk2 m p e n hm hp hpe hr hs ht

lemma graph_path_even {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) (hk2 : k^2 = 2*(1-k))
    {c : Bool} {p : V} {n : ℕ} (hr : Regular k p) (hs : ∀ q, ¬ Alt k (!c) p q)
    (ht : Chain k c p n) : n%2=0 := by
  cases ht with
  | stop => rfl
  | @next c p q n h htail =>
    obtain ⟨hw,hq,e,he,rfl⟩ := h
    cases c
    · exact any_axis_even hk hk' hk2 he hw hq hr hs htail
    · have hm : mirror k (p-rot k e) = mirror k p-reflectAxis e := by
        rw [mirror_sub,mirror_rot hk2]
      apply any_axis_even hk hk' hk2 (axis_reflect he) ((window_mirror hk2 _).mpr hw)
      · rw [← hm]
        exact (window_mirror hk2 _).mpr hq
      · exact regular_mirror hk2 hr
      · exact no_alt_mirror hk2 hs
      · rw [← hm]
        exact chain_mirror hk2 htail

end Nagel

/- A finite Hall obstruction in a graph of degree at most two gives a path with both ends on the same side. -/

namespace Nagel

inductive Ends {S : Type} (next : S → S → Prop) : S → ℕ → Prop
  | stop {s} : (∀ t, ¬ next s t) → Ends next s 0
  | step {s t n} : next s t → Ends next t n → Ends next s (n+1)

lemma finite_ends {S : Type} [Finite S] (next : S → S → Prop)
    (inj : ∀ a b c, next a c → next b c → a=b) {s : S}
    (hs : ∀ t, ¬ next t s) : ∃ n, Ends next s n := by
  classical
  by_contra h
  let f (a : S) := if hₐ : ∃ b, next a b then Classical.choose hₐ else a
  let q (n : ℕ) := f^[n] s
  have hx (a : S) (ha : ¬ ∃ n, Ends next a n) : ∃ b, next a b := by
    by_contra hn
    exact ha ⟨0,Ends.stop (fun b hb => hn ⟨b,hb⟩)⟩
  have hstep (n : ℕ) (hn : ¬ ∃ m, Ends next (q n) m) : next (q n) (q (n+1)) := by
    have hq : q (n+1)=f (q n) := Function.iterate_succ_apply' f n s
    rw [hq]
    simp only [f,dif_pos (hx _ hn)]
    exact Classical.choose_spec (hx _ hn)
  have hnone : ∀ n, ¬ ∃ m, Ends next (q n) m := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rintro ⟨m,hm⟩
      exact ih ⟨m+1,Ends.step (hstep n ih) hm⟩
  have hseq (n : ℕ) : next (q n) (q (n+1)) := hstep n (hnone n)
  have hi : Function.Injective q := by
    intro n m he
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => rfl
      | succ m => exact (hs _ (he.symm ▸ hseq m)).elim
    | succ n ih =>
      cases m with
      | zero => exact (hs _ (he ▸ hseq n)).elim
      | succ m => exact congrArg Nat.succ (ih (inj _ _ _ (hseq n) (he.symm ▸ hseq m)))
  exact not_injective_infinite_finite q hi

abbrev Edge {α β : Type} (R : α → β → Prop) := {p : α × β // R p.1 p.2}

def EdgeAlt {α β : Type} {R : α → β → Prop} (c : Bool) (u v : Edge R) : Prop :=
  u ≠ v ∧ if c then u.val.1=v.val.1 else u.val.2=v.val.2

def EdgeNext {α β : Type} {R : α → β → Prop}
    (p q : Bool × Edge R) : Prop := q.1 = !p.1 ∧ EdgeAlt p.1 p.2 q.2

lemma edgeAlt_symm {α β : Type} {R : α → β → Prop} {c : Bool} {u v : Edge R}
    (h : EdgeAlt c u v) : EdgeAlt c v u := by
  refine ⟨h.1.symm,?_⟩
  cases c <;> exact h.2.symm

def swapEdge {α β : Type} {R : α → β → Prop} (e : Edge (fun b a => R a b)) : Edge R :=
  ⟨e.val.swap,e.property⟩

lemma swapEdge_alt {α β : Type} {R : α → β → Prop} {c : Bool}
    {e f : Edge (fun b a => R a b)} :
    EdgeAlt (!c) (swapEdge e) (swapEdge f) ↔ EdgeAlt c e f := by
  have he : swapEdge e = swapEdge f ↔ e = f := by
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun q : Edge R => q.val.swap) h
    · intro h
      rw [h]
  cases c
  · change (swapEdge e ≠ swapEdge f ∧ e.val.2=f.val.2) ↔ (e≠f ∧ e.val.2=f.val.2)
    simp [ne_eq,he]
  · change (swapEdge e ≠ swapEdge f ∧ e.val.1=f.val.1) ↔ (e≠f ∧ e.val.1=f.val.1)
    simp [ne_eq,he]

lemma swapEdge_ends {α β : Type} {R : α → β → Prop}
    {p : Bool × Edge (fun b a => R a b)} {n : ℕ} (h : Ends EdgeNext p n) :
    Ends EdgeNext (!p.1,swapEdge p.2) n := by
  induction h with
  | stop hs =>
    apply Ends.stop
    rintro ⟨c,e⟩ ⟨he,ha⟩
    apply hs (!c,swapEdge e)
    exact ⟨by simpa using congrArg Bool.not he, (swapEdge_alt).mp (by simpa [swapEdge] using ha)⟩
  | step ha _ ih =>
    apply Ends.step _ ih
    exact ⟨congrArg Bool.not ha.1,swapEdge_alt.mpr ha.2⟩

lemma edge_fiber_card {α β : Type} {R : α → β → Prop} [DecidableRel R]
    (uniq : ∀ c (e f g : Edge R), EdgeAlt c e f → EdgeAlt c e g → f=g)
    (s : Finset α) (y : β) :
    (s.filter (fun x => R x y)).card ≤ 2 := by
  classical
  let t := s.filter (fun x => R x y)
  change t.card ≤ 2
  by_cases ht : 1 < t.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp ht
    have haR := (Finset.mem_filter.mp ha).2
    have hbR := (Finset.mem_filter.mp hb).2
    have sub : t ⊆ {a,b} := by
      intro x hx
      by_cases hxa : x=a
      · simp [hxa]
      have hxR := (Finset.mem_filter.mp hx).2
      have he := uniq false ⟨(a,y),haR⟩ ⟨(b,y),hbR⟩ ⟨(x,y),hxR⟩
        ⟨fun h => hab (congrArg (fun p : Edge R => p.val.1) h), rfl⟩
        ⟨fun h => hxa ((congrArg (fun p : Edge R => p.val.1) h).symm), rfl⟩
      have hxb : x=b := (congrArg (fun p : Edge R => p.val.1) he).symm
      simp [hxb]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · omega

lemma lookup_count {α β : Type} [DecidableEq β] {R : α → β → Prop}
    [DecidableRel R] (N : α → Finset β) (hN : ∀ x y, y ∈ N x ↔ R x y) (s : Finset α) :
    (∑ x ∈ s, (N x).card) = ∑ y ∈ s.biUnion N, (s.filter (fun x => R x y)).card := by
  classical
  change (∑ x ∈ s, (N x).card) = ∑ y ∈ s.biUnion N, (s.filter (fun x => R x y)).card
  rw [← Finset.card_sigma s N, ← Finset.card_sigma (s.biUnion N)]
  refine Finset.card_bij' (fun a _ => ⟨a.2,a.1⟩) (fun b _ => ⟨b.2,b.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp h
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a,ha,hb⟩,Finset.mem_filter.mpr ⟨ha,(hN _ _).mp hb⟩⟩
  · rintro ⟨b,a⟩ h
    obtain ⟨_,hh⟩ := Finset.mem_sigma.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_sigma.mpr ⟨ha,(hN _ _).mpr hb⟩

lemma parity_hall {α β : Type} [DecidableEq β] {R : α → β → Prop}
    (N : α → Finset β) (hN : ∀ x y, y ∈ N x ↔ R x y)
    (ne : ∀ x, (N x).Nonempty)
    (uniq : ∀ c (e f g : Edge R), EdgeAlt c e f → EdgeAlt c e g → f=g)
    (parity : ∀ c (e : Edge R) n, (∀ f, ¬ EdgeAlt (!c) e f) →
      Ends EdgeNext (c,e) n → n%2=0) :
    ∀ s : Finset α, s.card ≤ (s.biUnion N).card := by
  classical
  by_contra! bad
  have hbad : ∃ n, ∃ s : Finset α, s.card=n ∧ (s.biUnion N).card < n := by
    obtain ⟨s,hs⟩ := bad
    exact ⟨s.card,s,rfl,hs⟩
  obtain ⟨s,hsize,hdef⟩ := Nat.find_spec hbad
  have minimal (t : Finset α) (ht : t.card < s.card) : t.card ≤ (t.biUnion N).card := by
    by_contra! h
    exact (not_le_of_gt (hsize ▸ ht)) (Nat.find_min' hbad ⟨t,rfl,h⟩)
  have others {x y} (hx : x ∈ s) (hy : R x y) :
      ∃ x' ∈ s, x' ≠ x ∧ R x' y := by
    by_contra! h
    have hy' : y ∈ s.biUnion N := Finset.mem_biUnion.mpr ⟨x,hx,(hN _ _).mpr hy⟩
    have hsub : (s.erase x).biUnion N ⊆ (s.biUnion N).erase y := by
      intro b hb
      obtain ⟨a,ha,hab⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨hne,has⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_biUnion.mpr ⟨a,has,hab⟩⟩
      rintro rfl
      exact h a has hne ((hN _ _).mp hab)
    have hcnt := Finset.card_le_card hsub
    have hlt : (s.erase x).card < s.card := Finset.card_erase_lt_of_mem hx
    have hmin := minimal _ hlt
    rw [Finset.card_erase_of_mem hx] at hmin
    rw [Finset.card_erase_of_mem hy'] at hcnt
    have hpos := Finset.card_pos.mpr ⟨y,hy'⟩
    have hd : (s.biUnion N).card < s.card := by simpa only [hsize] using hdef
    omega
  have leaf : ∃ x ∈ s, (N x).card = 1 := by
    by_contra! h
    have hz (x) (hx : x ∈ s) : 2 ≤ (N x).card := by
      have hh := Finset.card_pos.mpr (ne x)
      have hn := h x hx
      omega
    have hsum₁ : 2 * s.card ≤ ∑ x ∈ s, (N x).card := by
      have hh := Finset.sum_le_sum (fun x hx => hz x hx)
      simpa [Nat.mul_comm] using hh
    have hsum₂ : (∑ y ∈ s.biUnion N, (s.filter (fun x => R x y)).card) ≤
        2 * (s.biUnion N).card := by
      have hh := Finset.sum_le_sum (s := s.biUnion N) (fun y _ => edge_fiber_card uniq s y)
      simpa [Nat.mul_comm] using hh
    have hh := lookup_count N hN s
    omega
  obtain ⟨x,hx,hcard⟩ := leaf
  obtain ⟨y,hy⟩ := ne x
  let e : Edge R := ⟨(x,y),(hN _ _).mp hy⟩
  have noA : ∀ f, ¬ EdgeAlt true e f := by
    intro f hh
    obtain ⟨hne,hx'⟩ := hh
    change x=f.val.1 at hx'
    have hf : f.val.2 ∈ N x := (hN _ _).mpr (hx' ▸ f.property)
    apply hne
    apply Subtype.ext
    apply Prod.ext
    · exact hx'
    · by_contra! hy'
      have ht := Finset.one_lt_card.mpr ⟨y,hy,f.val.2,hf,hy'⟩
      omega
  let E := {f : Edge R // f.val.1 ∈ s}
  let e₀ : E := ⟨e,hx⟩
  let Next (p q : Bool × E) := EdgeNext (p.1,p.2.val) (q.1,q.2.val)
  haveI : Finite E := by
    apply Finite.of_injective
      (fun f : E => (⟨f.val.val,Finset.mem_product.mpr
        ⟨f.property,Finset.mem_biUnion.mpr ⟨_,f.property,(hN _ _).mpr f.val.property⟩⟩⟩ :
           ↥(s.product (s.biUnion N))))
    intro a b hh
    exact Subtype.ext (Subtype.ext (congrArg (fun p : ↥(s.product (s.biUnion N)) => p.val) hh))
  have NextInj (a b c : Bool × E) (h₁ : Next a c) (h₂ : Next b c) : a=b := by
    have hcolor : a.1=b.1 := by
      have hh := congrArg Bool.not (h₁.1.symm.trans h₂.1)
      simpa using hh
    apply Prod.ext
    · exact hcolor
    · apply Subtype.ext
      exact uniq a.1 c.2.val a.2.val b.2.val (edgeAlt_symm h₁.2) (edgeAlt_symm (hcolor ▸ h₂.2))
  have hstart (p : Bool × E) : ¬ Next p (false,e₀) := by
    intro h
    have hp : p.1=true := by
      have he := congrArg Bool.not h.1
      simpa using he.symm
    exact noA p.2.val (edgeAlt_symm (hp ▸ h.2))
  obtain ⟨n,hn⟩ := finite_ends Next NextInj hstart
  have merge (c : Bool) (f : E) (g : Edge R) (h : EdgeAlt c f.val g) : g.val.1 ∈ s := by
    cases c
    · obtain ⟨g₀,hg₀,hne,hR⟩ := others f.property f.val.property
      let g' : Edge R := ⟨(g₀,f.val.val.2),hR⟩
      have hhh : EdgeAlt false f.val g' :=
        ⟨fun he => hne ((congrArg (fun w : Edge R => w.val.1) he).symm), rfl⟩
      have heq := uniq false f.val g' g hhh h
      exact heq ▸ hg₀
    · have he : f.val.val.1=g.val.1 := h.2
      exact he ▸ f.property
  have terminal (f : E) : ∃ p, Next (false,f) p := by
    obtain ⟨a,ha,han,haR⟩ := others f.property f.val.property
    let g : E := ⟨⟨(a,f.val.val.2),haR⟩,ha⟩
    exact ⟨(true,g),rfl,⟨fun he => han ((congrArg (fun w : Edge R => w.val.1) he).symm),rfl⟩⟩
  have lift {p : Bool × E} {m : ℕ} (h : Ends Next p m) :
      Ends EdgeNext (p.1,p.2.val) m ∧ (if p.1 then m%2=0 else m%2=1) := by
    induction h with
    | @stop p hs =>
      refine ⟨Ends.stop ?_,?_⟩
      · intro t ht
        let q : Bool × E := (t.1,⟨t.2,merge _ _ _ ht.2⟩)
        exact hs q ht
      · cases hp : p.1 with
        | true => simp
        | false =>
          obtain ⟨q,hq⟩ := terminal p.2
          have he : (false,p.2)=p := by apply Prod.ext <;> simp [hp]
          exact (hs q (he ▸ hq)).elim
    | @step p q m ha _ ih =>
      refine ⟨Ends.step ha ih.1,?_⟩
      have hc : q.1 = !p.1 := ha.1
      cases hp : p.1 <;> simp [hp] at hc ⊢ <;> have h := ih.2 <;> simp [hc] at h <;> omega
  obtain ⟨hh,he⟩ := lift hn
  have hnum := parity false e n noA hh
  simp at he
  omega

end Nagel

/- Local finiteness, coverage, and density of regular translates. -/

namespace Nagel

noncomputable def displacement (k : ℝ) (p : V) (u v : I) : V :=
  p - iv u + rot k (iv v)

def Neighbor (k : ℝ) (p : V) (u v : I) : Prop := Window k (displacement k p u v)

lemma displacement_regular {k : ℝ} {p : V} (hp : Regular k p) (u v : I) :
    Regular k (displacement k p u v) := by
  simpa [displacement,iv_neg,sub_eq_add_neg] using regular_translate hp (-u) v

lemma sqNorm_neg (p : V) : sqNorm (-p)=sqNorm p := by simp [sqNorm]

lemma sqNorm_diff_comm (p q : V) : sqNorm (p-q)=sqNorm (q-p) := by
  rw [show (p-q)= -(q-p) by abel,sqNorm_neg]

lemma sqNorm_bound (p q : V) : sqNorm p ≤ 2*(sqNorm (p-q)+sqNorm q) := by
  simp only [sqNorm,Prod.fst_sub,Prod.snd_sub]
  nlinarith only [sq_nonneg (p.1-2*q.1),sq_nonneg (p.2-2*q.2)]

lemma finite_sqNorm (C : ℝ) : Set.Finite {u : I | sqNorm (iv u) ≤ C} := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max C 1)
  have hn' : (1 : ℝ) ≤ n := by linarith [le_max_right C 1]
  have hnum : C < (n : ℝ)^2 := by
    have hm := mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hn')
    nlinarith [le_max_left C 1]
  apply (Finset.product (Finset.Icc (-(n:ℤ)) n) (Finset.Icc (-(n:ℤ)) n)).finite_toSet.subset
  rintro ⟨a,b⟩ h
  change (a : ℝ)^2 + (b : ℝ)^2 ≤ C at h
  have ha₁ : -(n:ℝ) ≤ (a:ℝ) := by
    by_contra! hs
    have hm := mul_nonneg (show 0 ≤ -(a:ℝ)-n by linarith) (show 0 ≤ -(a:ℝ)+n by linarith)
    nlinarith only [hm,hnum,h,sq_nonneg (b:ℝ)]
  have ha₂ : (a:ℝ) ≤ n := by
    by_contra! hs
    have hm := mul_nonneg (show 0 ≤ (a:ℝ)-n by linarith) (show 0 ≤ (a:ℝ)+n by linarith)
    nlinarith only [hm,hnum,h,sq_nonneg (b:ℝ)]
  have hb₁ : -(n:ℝ) ≤ (b:ℝ) := by
    by_contra! hs
    have hm := mul_nonneg (show 0 ≤ -(b:ℝ)-n by linarith) (show 0 ≤ -(b:ℝ)+n by linarith)
    nlinarith only [hm,hnum,h,sq_nonneg (a:ℝ)]
  have hb₂ : (b:ℝ) ≤ n := by
    by_contra! hs
    have hm := mul_nonneg (show 0 ≤ (b:ℝ)-n by linarith) (show 0 ≤ (b:ℝ)+n by linarith)
    nlinarith only [hm,hnum,h,sq_nonneg (a:ℝ)]
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast ha₁,by exact_mod_cast ha₂⟩,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast hb₁,by exact_mod_cast hb₂⟩⟩

lemma finite_dist_left {k : ℝ} (hk2 : k^2 = 2*(1-k)) (p : V) (u : I) (C : ℝ) :
    Set.Finite {v : I | sqNorm (displacement k p u v) ≤ C} := by
  let q := iv u-p
  refine (finite_sqNorm (2*(C+sqNorm q))).subset ?_
  intro v hv
  change sqNorm (iv v) ≤ _
  rw [← sqNorm_rot hk2]
  have he : rot k (iv v)-q = displacement k p u v := by dsimp [q,displacement]; abel
  change sqNorm (displacement k p u v) ≤ C at hv
  have h := sqNorm_bound (rot k (iv v)) q
  rw [he] at h
  linarith

lemma finite_dist_right (k : ℝ) (p : V) (v : I) (C : ℝ) :
    Set.Finite {u : I | sqNorm (displacement k p u v) ≤ C} := by
  let q := p+rot k (iv v)
  refine (finite_sqNorm (2*(C+sqNorm q))).subset ?_
  intro u hu
  change sqNorm (iv u) ≤ _
  have he : q-iv u = displacement k p u v := by dsimp [q,displacement]; abel
  change sqNorm (displacement k p u v) ≤ C at hu
  have h := sqNorm_bound (iv u) q
  rw [sqNorm_diff_comm (iv u) q,he] at h
  linarith

noncomputable def roundPoint (p : V) : I := (⌊p.1+1/2⌋,⌊p.2+1/2⌋)

lemma floor_bound (x : ℝ) : |x-(⌊x+1/2⌋:ℤ)| ≤ 1/2 := by
  have h₁ := Int.floor_le (x+1/2)
  have h₂ := Int.lt_floor_add_one (x+1/2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma covered_right {k : ℝ} (hk : 0 < k) {p : V} (hp : Regular k p) (v : I) :
    ∃ u, Neighbor k p u v := by
  let q := p+rot k (iv v)
  refine ⟨roundPoint q,window_of_clear ?_ (regular_clear (displacement_regular hp _ _))⟩
  have he : displacement k p (roundPoint q) v = q-iv (roundPoint q) := by
    dsimp [q,displacement]
    abel
  rw [he]
  rcases q with ⟨x,y⟩
  exact closed_square hk (floor_bound x) (floor_bound y)

lemma covered_left {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) {p : V}
    (hp : Regular k p) (u : I) : ∃ v, Neighbor k p u v := by
  let q := mirror k (iv u-p)
  let v := ireflect (roundPoint q)
  refine ⟨v,window_of_clear ?_ (regular_clear (displacement_regular hp _ _))⟩
  apply (closed_mirror hk2 _).mp
  have he : mirror k (displacement k p u v) = -(q-iv (roundPoint q)) := by
    unfold displacement
    rw [mirror_add,mirror_sub,mirror_rot hk2,reflect_iv]
    have hv : ireflect v = roundPoint q := by apply Prod.ext <;> simp [v,ireflect]
    rw [hv]
    dsimp [q]
    rw [mirror_sub]
    abel
  rw [he]
  rcases q with ⟨x,y⟩
  exact closed_square hk (by simpa [roundPoint,iv,abs_sub_comm] using floor_bound x)
    (by simpa [roundPoint,iv,abs_sub_comm] using floor_bound y)

lemma abs_affine_root {A B d t : ℝ} (hB : B ≠ 0) (h : |A-B*t|=d) :
    ∃ s : Bool, (A-(if s then d else -d))/B=t := by
  by_cases hs : 0 ≤ A-B*t
  · rw [abs_of_nonneg hs] at h
    exact ⟨true,(div_eq_iff hB).mpr (by simp; linarith)⟩
  · rw [abs_of_neg (lt_of_not_ge hs)] at h
    exact ⟨false,(div_eq_iff hB).mpr (by simp; linarith)⟩

lemma dense_regular_params {k : ℝ} (hk : 0 < k) (p : V) :
    Dense {t : ℝ | Regular k (p-(t,0))} := by
  let center (i : I × I × Bool) := p+iv i.1+rot k (iv i.2.1)
  let f₁ (i : I × I × Bool) := (form₁ k (center i)-(if i.2.2 then wide k else -wide k))/(1+k)
  let f₂ (i : I × I × Bool) := form₂ k (center i)-(if i.2.2 then wide k else -wide k)
  let f₃ (i : I × I × Bool) := (form₃ k (center i)-(if i.2.2 then tall k else -tall k))/(3+k)
  let f₄ (i : I × I × Bool) := (form₄ k (center i)-(if i.2.2 then tall k else -tall k))/(-1)
  let bad := Set.range f₁ ∪ Set.range f₂ ∪ Set.range f₃ ∪ Set.range f₄
  have hcount : bad.Countable :=
    (((Set.countable_range f₁).union (Set.countable_range f₂)).union
      (Set.countable_range f₃)).union (Set.countable_range f₄)
  apply (hcount.dense_compl ℝ).mono
  intro t ht a b
  have ht' : t ∉ bad := ht
  let q := p+iv a+rot k (iv b)
  have e₁ : form₁ k (p-(t,0)+iv a+rot k (iv b)) = form₁ k q-(1+k)*t := by
    simp [q,form₁]; ring
  have e₂ : form₂ k (p-(t,0)+iv a+rot k (iv b)) = form₂ k q-1*t := by
    simp [q,form₂]; ring
  have e₃ : form₃ k (p-(t,0)+iv a+rot k (iv b)) = form₃ k q-(3+k)*t := by
    simp [q,form₃]; ring
  have e₄ : form₄ k (p-(t,0)+iv a+rot k (iv b)) = form₄ k q-(-1)*t := by
    simp [q,form₄]; ring
  simp only [Clear,e₁,e₂,e₃,e₄]
  refine ⟨?_,?_,?_,?_⟩ <;> intro he
  · obtain ⟨s,hs⟩ := abs_affine_root (by linarith : 1+k≠0) he
    exact ht' (Or.inl (Or.inl (Or.inl ⟨(a,b,s),hs⟩)))
  · obtain ⟨s,hs⟩ := abs_affine_root (one_ne_zero : (1:ℝ)≠0) he
    exact ht' (Or.inl (Or.inl (Or.inr ⟨(a,b,s),by simpa using hs⟩)))
  · obtain ⟨s,hs⟩ := abs_affine_root (by linarith : 3+k≠0) he
    exact ht' (Or.inl (Or.inr ⟨(a,b,s),hs⟩))
  · obtain ⟨s,hs⟩ := abs_affine_root (by norm_num : (-1:ℝ)≠0) he
    exact ht' (Or.inr ⟨(a,b,s),hs⟩)

lemma iv_injective : Function.Injective iv := by
  intro a b h
  apply Prod.ext
  · have he : (a.1:ℝ)=(b.1:ℝ) := congrArg Prod.fst h
    exact_mod_cast he
  · have he : (a.2:ℝ)=(b.2:ℝ) := congrArg Prod.snd h
    exact_mod_cast he

lemma rot_injective {k : ℝ} (hk2 : k^2 = 2*(1-k)) : Function.Injective (rot k) := by
  intro p q h
  have h' := congrArg (mirror k) h
  rw [mirror_rot hk2,mirror_rot hk2] at h'
  apply Prod.ext
  · have he := congrArg Prod.fst h'
    exact he
  · exact neg_inj.mp (congrArg Prod.snd h')

lemma axis_nonzero {e : V} (he : Axis e) : e ≠ 0 := by
  rcases he with rfl|rfl|rfl|rfl <;> norm_num [Prod.ext_iff]

lemma integer_axis {u : I} (hne : u ≠ 0) (h : sqNorm (iv u) < 2) : Axis (iv u) := by
  rcases u with ⟨a,b⟩
  change (a:ℝ)^2 + (b:ℝ)^2 < 2 at h
  have h' : a^2+b^2 < 2 := by exact_mod_cast h
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra! hs
      have hmul := mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)
      nlinarith only [h',hmul,sq_nonneg b]
    · by_contra! hs
      have hmul := mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)
      nlinarith only [h',hmul,sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor
    · by_contra! hs
      have hmul := mul_nonneg (show 0 ≤ -b-2 by omega) (show 0 ≤ -b+2 by omega)
      nlinarith only [h',hmul,sq_nonneg a]
    · by_contra! hs
      have hmul := mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ b+2 by omega)
      nlinarith only [h',hmul,sq_nonneg a]
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num [Axis,iv,Prod.ext_iff] at *

end Nagel

/- The two Hall conditions for every regular translate. -/

namespace Nagel

lemma iv_sub (a b : I) : iv (a-b)=iv a-iv b := by
  simp [sub_eq_add_neg,iv_add,iv_neg]

noncomputable def edgePoint {k : ℝ} {p : V} (e : Edge (Neighbor k p)) : V :=
  displacement k p e.val.1 e.val.2

lemma alt_of_edgeAlt {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) {p : V}
    {c : Bool} {e f : Edge (Neighbor k p)} (h : EdgeAlt c e f) :
    Alt k c (edgePoint e) (edgePoint f) := by
  rcases e with ⟨⟨u,v⟩,huv⟩
  rcases f with ⟨⟨a,b⟩,hab⟩
  obtain ⟨hne,hc⟩ := h
  change Window k (displacement k p u v) at huv
  change Window k (displacement k p a b) at hab
  have hclose := short_difference (norm_window hk hk2 huv) (norm_window hk hk2 hab)
  cases c
  · change v=b at hc
    subst b
    have hneq : a-u ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      subst a
      exact hne rfl
    have heq : displacement k p u v-displacement k p a v = iv (a-u) := by
      rw [iv_sub]
      unfold displacement
      abel
    rw [heq] at hclose
    refine ⟨huv,hab,iv (a-u),integer_axis hneq hclose,?_⟩
    change displacement k p a v=displacement k p u v-iv (a-u)
    rw [← heq]
    abel
  · change u=a at hc
    subst a
    have hneq : v-b ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      subst b
      exact hne rfl
    have heq : displacement k p u v-displacement k p u b = rot k (iv (v-b)) := by
      rw [iv_sub,rot_sub]
      unfold displacement
      abel
    rw [heq,sqNorm_rot hk2] at hclose
    refine ⟨huv,hab,iv (v-b),integer_axis hneq hclose,?_⟩
    change displacement k p u b=displacement k p u v-rot k (iv (v-b))
    rw [← heq]
    abel

lemma edgeAlt_of_alt {k : ℝ} {p : V} {c : Bool} {e : Edge (Neighbor k p)} {q : V}
    (h : Alt k c (edgePoint e) q) :
    ∃ f, EdgeAlt c e f ∧ edgePoint f=q := by
  rcases e with ⟨⟨u,v⟩,huv⟩
  obtain ⟨_,hq,d,hd,he⟩ := h
  obtain ⟨b,rfl⟩ := axis_iv hd
  have hb : b ≠ 0 := by
    rintro rfl
    exact axis_nonzero hd iv_zero
  cases c
  · change q=displacement k p u v-iv b at he
    have hq' : displacement k p (u+b) v=q := by
      rw [he,displacement,iv_add]
      unfold displacement
      abel
    let f : Edge (Neighbor k p) := ⟨(u+b,v),by rw [Neighbor,hq']; exact hq⟩
    refine ⟨f,⟨?_,rfl⟩,hq'⟩
    intro hh
    have ht : u=u+b := congrArg (fun g : Edge (Neighbor k p) => g.val.1) hh
    apply hb
    exact add_left_cancel (show u+b=u+0 by simpa using ht.symm)
  · change q=displacement k p u v-rot k (iv b) at he
    have hq' : displacement k p u (v-b)=q := by
      rw [he,displacement,iv_sub,rot_sub]
      unfold displacement
      abel
    let f : Edge (Neighbor k p) := ⟨(u,v-b),by rw [Neighbor,hq']; exact hq⟩
    refine ⟨f,⟨?_,rfl⟩,hq'⟩
    intro hh
    have ht : v=v-b := congrArg (fun g : Edge (Neighbor k p) => g.val.2) hh
    apply hb
    exact (sub_eq_self.mp ht.symm)

lemma neighbor_unique {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) {p : V}
    (c : Bool) (e f g : Edge (Neighbor k p)) (hf : EdgeAlt c e f) (hg : EdgeAlt c e g) :
    f=g := by
  have he := alt_unique hk hk2 (alt_of_edgeAlt hk hk2 hf) (alt_of_edgeAlt hk hk2 hg)
  obtain ⟨_,hf₀⟩ := hf
  obtain ⟨_,hg₀⟩ := hg
  apply Subtype.ext
  apply Prod.ext
  · cases c
    · have h : f.val.2=g.val.2 := hf₀.symm.trans hg₀
      change displacement k p f.val.1 f.val.2 = displacement k p g.val.1 g.val.2 at he
      rw [h] at he
      unfold displacement at he
      exact iv_injective ((sub_right_inj.mp (add_right_cancel he)))
    · exact hf₀.symm.trans hg₀
  · cases c
    · exact hf₀.symm.trans hg₀
    · have h : f.val.1=g.val.1 := hf₀.symm.trans hg₀
      change displacement k p f.val.1 f.val.2 = displacement k p g.val.1 g.val.2 at he
      rw [h] at he
      unfold displacement at he
      exact iv_injective (rot_injective hk2 (add_left_cancel he))

lemma chain_of_edges {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) {p : V}
    {q : Bool × Edge (Neighbor k p)} {n : ℕ} (h : Ends EdgeNext q n) :
    Chain k q.1 (edgePoint q.2) n := by
  induction h with
  | stop hs =>
    apply Chain.stop
    intro q' h'
    obtain ⟨f,hf,_⟩ := edgeAlt_of_alt h'
    exact hs (_,f) ⟨rfl,hf⟩
  | step h _ ih =>
    apply Chain.next (alt_of_edgeAlt hk hk2 h.2)
    rwa [← h.1]

lemma neighbor_parity {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) (hk2 : k^2 = 2*(1-k))
    {p : V} (hr : Regular k p) (c : Bool) (e : Edge (Neighbor k p)) (n : ℕ)
    (hs : ∀ f, ¬ EdgeAlt (!c) e f) (ht : Ends EdgeNext (c,e) n) : n%2=0 := by
  apply graph_path_even hk hk' hk2 (displacement_regular hr e.val.1 e.val.2)
  · intro q hq
    obtain ⟨f,hf,_⟩ := edgeAlt_of_alt hq
    exact hs f hf
  · exact chain_of_edges (by linarith) hk2 ht

lemma swapEdge_twice {α β : Type} {R : α → β → Prop}
    (p : Edge R) : swapEdge (R := R) (swapEdge (R := fun b a => R a b) p)=p := by
  cases p with
  | mk p h => cases p; rfl

lemma swapEdge_injective {α β : Type} {R : α → β → Prop} :
    Function.Injective (swapEdge (R := R)) := by
  intro e f h
  have hh := congrArg (swapEdge (R := fun b a => R a b)) h
  simpa only [swapEdge_twice] using hh

theorem generic_matching {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4) (hk2 : k^2 = 2*(1-k))
    {p : V} (hr : Regular k p) :
    ∃ f : I ≃ I, ∀ u, Neighbor k p u (f u) := by
  classical
  have hk₀ : 0 < k := by linarith
  let f₀ (u : I) : Finset I := ((finite_dist_left hk2 p u (1/2)).subset
    (fun _ h => (norm_window hk₀ hk2 h).le : {v : I | Neighbor k p u v} ⊆ _)).toFinset
  let g₀ (v : I) : Finset I := ((finite_dist_right k p v (1/2)).subset
    (fun _ h => (norm_window hk₀ hk2 h).le : {u : I | Neighbor k p u v} ⊆ _)).toFinset
  have hf₀ (u v : I) : v ∈ f₀ u ↔ Neighbor k p u v := Set.Finite.mem_toFinset _
  have hg₀ (v u : I) : u ∈ g₀ v ↔ Neighbor k p u v := Set.Finite.mem_toFinset _
  have hleft := parity_hall f₀ hf₀
    (fun u => let ⟨v,hv⟩ := covered_left hk₀ hk2 hr u; ⟨v,(hf₀ _ _).mpr hv⟩)
    (neighbor_unique hk₀ hk2) (neighbor_parity hk hk' hk2 hr)
  have hright := parity_hall g₀ hg₀
    (fun v => let ⟨u,hu⟩ := covered_right hk₀ hr v; ⟨u,(hg₀ _ _).mpr hu⟩)
    (fun c e f g hf hg => swapEdge_injective
      (neighbor_unique hk₀ hk2 (!c) (swapEdge e) (swapEdge f) (swapEdge g)
        (swapEdge_alt.mpr hf) (swapEdge_alt.mpr hg)))
    (fun c e n hno ht => neighbor_parity hk hk' hk2 hr (!c) (swapEdge e) n
      (by
        intro f hf
        let g := swapEdge (R := fun a b => Neighbor k p b a) f
        apply hno g
        apply swapEdge_alt.mp
        simpa only [g,Bool.not_not,swapEdge_twice] using hf)
      (swapEdge_ends ht))
  obtain ⟨f,hfi,hfr⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective f₀).mp hleft
  obtain ⟨g,hgi,hgr⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective g₀).mp hright
  obtain ⟨h,hbij,hh⟩ := Function.Embedding.schroeder_bernstein_of_rel hfi hgi (Neighbor k p)
    (fun u => (hf₀ _ _).mp (hfr u)) (fun v => (hg₀ _ _).mp (hgr v))
  exact ⟨Equiv.ofBijective h hbij,hh⟩

end Nagel

/- The closed distance bound at an arbitrary phase. -/

namespace Nagel

open Filter
open scoped Topology

lemma lim_injection {α β : Type} [DecidableEq β] (G : Set ℝ) (hG : Dense G)
    (R : α → β → Prop) (Rnear : ℝ → α → β → Prop)
    (N C : α → Finset β) (hN : ∀ x y, y ∈ N x ↔ R x y)
    (hb : ∀ t, |t| < 1 → ∀ x y, Rnear t x y → y ∈ C x)
    (hlim : ∀ x y, ∀ᶠ t : ℝ in 𝓝 0, Rnear t x y → R x y)
    (hmatch : ∀ t ∈ G, ∃ f : α → β, Function.Injective f ∧ ∀ x, Rnear t x (f x)) :
    ∃ f : α → β, Function.Injective f ∧ ∀ x, R x (f x) := by
  classical
  suffices hall : ∀ s : Finset α, s.card ≤ (s.biUnion N).card by
    obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
    exact ⟨f,hi,fun x => (hN _ _).mp (hf x)⟩
  intro s
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ s, ∀ y ∈ C x, Rnear t x y → R x y :=
    (s.eventually_all).mpr fun x _ => ((C x).eventually_all).mpr fun y _ => hlim x y
  have hb₀ : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := by
    apply (isOpen_lt continuous_abs continuous_const).mem_nhds
    norm_num
  obtain ⟨t,ht,hg⟩ := mem_closure_iff_nhds.mp (hG 0) _ (hb₀.and he)
  have ht₀ : |t| < 1 := ht.1
  have ht₁ : ∀ x ∈ s, ∀ y ∈ C x, Rnear t x y → R x y := ht.2
  obtain ⟨f,hfi,hf⟩ := hmatch t hg
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injective s hfi).symm
    _ ≤ (s.biUnion N).card := Finset.card_le_card (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have hC : f x ∈ C x := hb t ht₀ x (f x) (hf x)
      exact Finset.mem_biUnion.mpr ⟨x,hx,(hN _ _).mpr (ht₁ x hx (f x) hC (hf x))⟩)

lemma displacement_translate (k : ℝ) (p : V) (t : ℝ) (u v : I) :
    displacement k (p-(t,0)) u v = displacement k p u v-(t,0) := by
  unfold displacement
  abel

lemma uniform_neighbor_bound {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k))
    {p : V} {t : ℝ} (ht : |t| < 1) {u v : I} (h : Neighbor k (p-(t,0)) u v) :
    sqNorm (displacement k p u v) ≤ 3 := by
  have hh := norm_window hk hk2 h
  have hb := sqNorm_bound (displacement k p u v) (t,0)
  rw [← displacement_translate] at hb
  have hs : sqNorm ((t,0) : V) ≤ 1 := by
    have hp := abs_lt.mp ht
    have hm := mul_nonneg (sub_nonneg.mpr hp.2.le) (show 0 ≤ 1+t by linarith [hp.1])
    simp only [sqNorm,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
    nlinarith only [hm]
  linarith

lemma limiting_neighbor {k : ℝ} (hk : 0 < k) (hk2 : k^2 = 2*(1-k)) (p : V) (u v : I) :
    ∀ᶠ t : ℝ in 𝓝 0, Neighbor k (p-(t,0)) u v → sqNorm (displacement k p u v) ≤ 1/2 := by
  by_cases h : sqNorm (displacement k p u v) ≤ 1/2
  · exact Filter.Eventually.of_forall (fun _ _ => h)
  · have hc : Continuous (fun t : ℝ => sqNorm (displacement k (p-(t,0)) u v)) := by
      simp only [displacement_translate,sqNorm,Prod.fst_sub,Prod.snd_sub]
      fun_prop
    have ho : IsOpen {t : ℝ | 1/2 < sqNorm (displacement k (p-(t,0)) u v)} :=
      isOpen_lt continuous_const hc
    have hn : ∀ᶠ t : ℝ in 𝓝 0, 1/2 < sqNorm (displacement k (p-(t,0)) u v) := by
      apply ho.mem_nhds
      simpa [displacement_translate,Prod.mk_zero_zero] using lt_of_not_ge h
    exact hn.mono fun _ h' hw => ((not_lt_of_ge (norm_window hk hk2 hw).le) h').elim

theorem matching_at_phase {k : ℝ} (hk : 7/10 < k) (hk' : k < 3/4)
    (hk2 : k^2 = 2*(1-k)) (p : V) :
    ∃ f : I ≃ I, ∀ u, sqNorm (displacement k p u (f u)) ≤ 1/2 := by
  classical
  have hk₀ : 0 < k := by linarith
  let G := {t : ℝ | Regular k (p-(t,0))}
  have hG : Dense G := dense_regular_params hk₀ p
  let R (u v : I) := sqNorm (displacement k p u v) ≤ 1/2
  let N (u : I) := (finite_dist_left hk2 p u (1/2)).toFinset
  let C (u : I) := (finite_dist_left hk2 p u 3).toFinset
  let N' (v : I) := (finite_dist_right k p v (1/2)).toFinset
  let C' (v : I) := (finite_dist_right k p v 3).toFinset
  obtain ⟨f,hfi,hf⟩ := lim_injection G hG R (fun t => Neighbor k (p-(t,0))) N C
    (fun _ _ => Set.Finite.mem_toFinset _)
    (fun _ ht _ _ h => (Set.Finite.mem_toFinset _).mpr (uniform_neighbor_bound hk₀ hk2 ht h))
    (limiting_neighbor hk₀ hk2 p)
    (by
      intro t ht
      obtain ⟨f,hf⟩ := generic_matching hk hk' hk2 (show Regular k (p-(t,0)) from ht)
      exact ⟨f,f.injective,hf⟩)
  obtain ⟨g,hgi,hg⟩ := lim_injection G hG (fun v u => R u v)
    (fun t v u => Neighbor k (p-(t,0)) u v) N' C'
    (fun _ _ => Set.Finite.mem_toFinset _)
    (fun _ ht _ _ h => (Set.Finite.mem_toFinset _).mpr (uniform_neighbor_bound hk₀ hk2 ht h))
    (fun v u => limiting_neighbor hk₀ hk2 p u v)
    (by
      intro t ht
      obtain ⟨f,hf⟩ := generic_matching hk hk' hk2 (show Regular k (p-(t,0)) from ht)
      exact ⟨f.symm,f.symm.injective,fun v => by simpa using hf (f.symm v)⟩)
  obtain ⟨m,hmi,hm⟩ := Function.Embedding.schroeder_bernstein_of_rel hfi hgi R hf hg
  exact ⟨Equiv.ofBijective m hmi,hm⟩

end Nagel

/-
Nagel's matching problem from OEIS A307446, https://oeis.org/A307446.
For the general connection with finite Hall obstructions, see I. Sterling and T. Sterling,
Approximating Planar Rotations, Section 5, https://link.springer.com/content/pdf/10.1007/PL00009409.pdf.
-/
theorem OMA.solution : type_of% @OMA.S_oeis_a307446.main := by
  let k : ℝ := Real.sqrt 3-1
  have hsq : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hpos := Real.sqrt_nonneg 3
  have hk : 7/10 < k := by
    dsimp [k]
    by_contra! h
    have hm := mul_nonneg (show 0 ≤ 17/10-Real.sqrt 3 by linarith)
      (show 0 ≤ 17/10+Real.sqrt 3 by linarith)
    nlinarith only [hsq,hm]
  have hk' : k < 3/4 := by
    dsimp [k]
    by_contra! h
    have hm := mul_nonneg (show 0 ≤ Real.sqrt 3-7/4 by linarith)
      (show 0 ≤ 7/4+Real.sqrt 3 by linarith)
    nlinarith only [hsq,hm]
  have hk2 : k^2=2*(1-k) := by dsimp [k]; nlinarith only [hsq]
  obtain ⟨f,hf⟩ := Nagel.matching_at_phase hk hk' hk2 (-1/2,-1/2)
  refine ⟨f,fun u => ?_⟩
  have he : OMA.S_oeis_a307446.squaredDistance u (f u) =
    4*Nagel.sqNorm (Nagel.displacement k (-1/2,-1/2) u (f u)) := by
    simp only [OMA.S_oeis_a307446.squaredDistance,OMA.S_oeis_a307446.oddPoint,
      OMA.S_oeis_a307446.rotatedEvenPoint,Nagel.sqNorm,Nagel.displacement,Nagel.rot,Nagel.iv,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    dsimp [k]
    ring
  rw [he]
  linarith [hf u]
