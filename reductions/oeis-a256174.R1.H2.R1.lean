import OMAReductions.R_oeis_a256174_R1

/-!
# Boomerang returns when one consecutive factor is three times a prime power

Write q = p^e. A balanced short return at b = 3q or b = 3q - 1 has fewer
than 3q additions on each alternating side. A run divisible by q has weight
one or two, and both sides together use at most four units of weight.
After removing common factors, the other runs project onto the first
coordinate modulo p. The finite integer calculation below handles every
possible arrangement of the weighted runs and projections.

The constant used in the test is the least common multiple of the absolute
final coordinate differences for both signs. Its prime factors are
2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 53, 59, 83, 109.

The alternating-count argument comes from the parent reduction. The
distinction between projecting and nonprojecting runs builds on thehalvo's
desk notes about a fixed cofactor and a prime. Here the parameter is a prime
power of any positive exponent, with an explicit finite exceptional set.
-/

namespace OMA.R_oeis_a256174_R1_H2_R1
open OMA.S_oeis_a256174

/-- Read positive addition runs in reverse chronological order. The Boolean
indicates whether a final reciprocal is still pending. -/
private theorem normalize (n : ℕ) (w : List Bool) :
    let v := w.foldl (fun x op => if op then x + 1 / (n:ℚ) else x⁻¹) 1
    let c := w.foldl (fun (s : ℕ × ℕ) op => if op then (s.1 + 1, s.2) else s.swap) (0, 0)
    ∃ rs : List ℕ, ∃ flip : Bool, (∀ r ∈ rs, 0 < r) ∧
      (let z := rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / n) 1
       v = if flip then z⁻¹ else z) ∧
      (let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
       c = if flip then t.swap else t) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], false, by simp, rfl, rfl⟩
  | append_singleton w op ih =>
    obtain ⟨rs, f, pos, hv, hc⟩ := ih
    dsimp only at hv hc ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hv, hc]
    cases op
    · refine ⟨rs, !f, pos, ?_, ?_⟩ <;> cases f <;> simp
    · cases f
      · cases rs with
        | nil => exact ⟨[1], false, by simp, by simp, by simp⟩
        | cons r rs =>
          refine ⟨(r + 1)::rs, false, ?_, ?_, ?_⟩
          · simpa using (show 0 < r + 1 ∧ ∀ i ∈ rs, 0 < i from
                ⟨by omega, fun i hi => pos i (by simp [hi])⟩)
          · simp; ring
          · simp [Nat.add_assoc]
      · exact ⟨1::rs, false, by simpa using pos, by simp, by simp⟩

private theorem runCounts (rs : List ℕ) :
    let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
    t.1 + t.2 = rs.sum ∧ ∀ r ∈ rs, r ≤ max t.1 t.2 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    dsimp only [List.foldr_cons, List.sum_cons] at *
    obtain ⟨h, h'⟩ := ih
    constructor
    · omega
    · intro i hi
      rcases List.mem_cons.mp hi with e|e
      · omega
      · have := h' i e; omega

private theorem wordCounts (w : List Bool) (a b : ℕ) :
    let c := w.foldl (fun (s : ℕ × ℕ) op => if op then (s.1 + 1, s.2) else s.swap) (a, b)
    c.1 + c.2 = w.count true + a + b := by
  induction w generalizing a b with
  | nil => simp
  | cons op w ih =>
    cases op <;> simp only [List.foldl_cons, Bool.false_eq_true, if_false, if_true,
      Prod.swap_prod_mk, List.count_cons]
    · have := ih b a; simp at *; omega
    · have := ih (a + 1) b; simp at *; omega

private theorem wordValue (n : ℕ) (hn : 0 < n) (w : List Bool) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    let v := w.foldl (fun (s : ℕ × ℕ) op => if op then (n * s.1 + s.2, n * s.2) else s.swap) (a, b)
    0 < v.2 ∧ w.foldl (fun x op => if op then x + 1 / (n:ℚ) else x⁻¹) ((a:ℚ) / b) =
      (v.1:ℚ) / v.2 := by
  induction w generalizing a b with
  | nil => exact ⟨hb, rfl⟩
  | cons op w ih =>
    cases op
    · simpa [List.foldl, inv_div] using ih b a hb ha
    · have h : (a:ℚ) / b + 1 / n = ((n * a + b:ℕ):ℚ) / (n * b:ℕ) := by
        push_cast
        field_simp
      simpa only [List.foldl_cons, if_true, h] using ih (n * a + b) (n * b) (by positivity) (by positivity)

/-- Strip common powers of p from a low run without dividing by a nonunit
inside the residue field. -/
private theorem strip (p : ℕ) (hp : 0 < p) (e r : ℕ) (h : ¬ p ^ e ∣ r) :
    ∃ t a d : ℕ, 0 < t ∧ r = t * a ∧ p ^ e = t * d ∧ ¬ p ∣ a ∧ p ∣ d := by
  induction e generalizing r with
  | zero => simp at h
  | succ e ih =>
    by_cases hr : p ∣ r
    · obtain ⟨k, rfl⟩ := hr
      have hk : ¬ p ^ e ∣ k := by
        rintro ⟨l, rfl⟩; apply h; exact ⟨l, by rw [pow_succ', Nat.mul_assoc]⟩
      obtain ⟨t, a, d, ht, ha, hd, hpa, hpd⟩ := ih k hk
      exact ⟨p * t, a, d, by positivity, by rw [ha]; ring, by rw [pow_succ', hd]; ring, hpa, hpd⟩
    · exact ⟨1, r, p ^ (e + 1), by decide, by simp, by simp, hr, by rw [pow_succ']; exact dvd_mul_right _ _⟩

/-- The two integer coordinates encode the exact fraction. Their images
in the prime field agree with a bounded integer matrix calculation up to
one common nonzero scalar. Each nonprojecting run costs at least q. -/
private theorem shadow (p e m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (j : ℤ) (hj : (m : ZMod p) = (j : ZMod p)) (rs : List ℕ)
    (pos : ∀ r ∈ rs, 0 < r) (short : ∀ r ∈ rs, r < 3 * p ^ e)
    (S : ℕ → List (ℤ × ℤ)) (start : (1, 0) ∈ S 0)
    (low : ∀ h x y, (x, y) ∈ S h → (x, 0) ∈ S h)
    (high : ∀ h x y, (x, y) ∈ S h ∨ (x = 1 ∧ y = 1) →
      ∀ k : ℕ, k = 1 ∨ k = 2 → ((k:ℤ) * x + j * y, j * x) ∈ S (h + k)) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧
      rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹+r / (p ^ e * m:ℕ)) 1 = (A:ℚ) / B ∧
      ∃ h : ℕ, ∃ x y : ℤ, ∃ u : ZMod p, h ≤ (rs.map fun r => r / p ^ e).sum ∧ u ≠ 0 ∧
        ((x, y) ∈ S h ∨ (rs = [] ∧ h = 0 ∧ x = 1 ∧ y = 1)) ∧
        (A:ZMod p) = u * x ∧ (B:ZMod p) = u * y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < p ^ e := by positivity
  induction rs with
  | nil => exact ⟨1, 1, by decide, by decide, by simp, 0, 1, 1, 1, by simp, one_ne_zero,
      Or.inr ⟨rfl, rfl, rfl, rfl⟩, by simp, by simp⟩
  | cons r rs ih =>
    have hr := pos r (by simp)
    have hrs := short r (by simp)
    obtain ⟨A, B, hA, hB, hv, h, x, y, u, cost, hu, mem, ha, hb⟩ := ih
      (fun i hi => pos i (by simp [hi])) (fun i hi => short i (by simp [hi]))
    simp only [List.foldr_cons, hv]
    by_cases hdiv : p ^ e ∣ r
    · obtain ⟨k, rfl⟩ := hdiv
      have hk : k = 1 ∨ k = 2 := by
        have : k < 3 := Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_comm] using hrs : p ^ e * k < p ^ e * 3)
        have : 0 < k := Nat.pos_of_mul_pos_left hr
        omega
      refine ⟨k * A + m * B, m * A, by positivity, by positivity, ?_, h + k, (k:ℤ) * x + j * y, j * x, u, ?_, hu,
        Or.inl (high h x y (mem.imp_right (fun e => e.2.2)) k hk), ?_, ?_⟩
      · push_cast
        field_simp; ring
      · simp only [List.map_cons, List.sum_cons, Nat.mul_div_cancel_left _ hq]
        omega
      · push_cast; rw [ha, hb, hj]; ring
      · push_cast; rw [ha, hj]; ring
    · obtain ⟨t, a, d, ht, er, eqn, unit, zero⟩ := strip p hp e r hdiv
      have hd : 0 < d := by rw [eqn] at hq; exact Nat.pos_of_mul_pos_left hq
      have ha' : (a : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using unit
      have hd' : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr zero
      refine ⟨a * A + d * m * B, d * m * A, by positivity, by positivity, ?_, h, x, 0, (a:ZMod p) * u,
        by simp only [List.map_cons, List.sum_cons]; exact le_trans cost (Nat.le_add_left _ _), mul_ne_zero ha' hu, Or.inl ?_, ?_, ?_⟩
      · rw [er, eqn]; push_cast; field_simp; ring
      · rcases mem with h|⟨_, rfl, rfl, rfl⟩
        · exact low _ _ _ h
        · exact start
      · push_cast; rw [ha, hd']; ring
      · push_cast; rw [hd']; ring

private theorem weights (rs : List ℕ) (q : ℕ) :
    let cost := (rs.map fun r => r / q).sum
    let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
    cost ≤ t.1 / q + t.2 / q := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons] at *
    generalize rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0) = t at *
    have h : t.2 / q + r / q ≤ (t.2 + r) / q := Nat.div_add_div_le_add_div
    omega

/- Four units of high-run weight suffice when both alternating totals are
below 3q. Enumerate the two possible high matrices with intervening projections. -/
set_option maxRecDepth 8192 in
private theorem finiteShadow (p e m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (j : ℤ) (hj : (m : ZMod p) = (j : ZMod p)) (sign : j=3 ∨ j= -3)
    (rs : List ℕ) (ne : rs ≠ []) (pos : ∀ r ∈ rs, 0 < r)
    (short : ∀ r ∈ rs, r < 3 * p ^ e) (budget : (rs.map fun r => r / p ^ e).sum ≤ 4)
    (primeOK : ¬ p ∣ 1059118675701801114400) :
    rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹+r / (p ^ e * m:ℕ)) 1 ≠ 1 := by
  let next := fun (k : ℤ) (xs : List (ℤ × ℤ)) =>
    (((1, 1)::xs).flatMap fun v => [(k * v.1 + j * v.2, j * v.1), (k * v.1 + j * v.2, 0)])
  let layers : ℕ → List (ℤ × ℤ) × List (ℤ × ℤ) := fun h =>
    Nat.rec ([],[(1, 0)]) (fun i t => (t.2, t.2 ++ next 1 t.2 ++
      (if i=0 then [] else next 2 t.1))) h
  let S := fun h => (layers h).2
  have succ (h : ℕ) : S (h + 1) = S h ++ next 1 (S h) ++
      (if h=0 then [] else next 2 (layers h).1) := rfl
  have extend (h : ℕ) : S h ⊆ S (h + 1) := by intro v hv; rw [succ]; simp [hv]
  have nextLow (k : ℤ) (xs : List (ℤ × ℤ)) (x y : ℤ) (h : (x, y) ∈ next k xs) :
      (x, 0) ∈ next k xs := by
    obtain ⟨v, hv, mem⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨v, hv, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem ⊢
    rcases mem with h|h <;> simp [h.1]
  have low (h : ℕ) (x y : ℤ) : (x, y) ∈ S h → (x, 0) ∈ S h := by
    induction h with
    | zero => simp [S, layers]; tauto
    | succ h ih =>
      rw [succ]
      split <;> simp only [List.mem_append, List.not_mem_nil, or_false] <;>
        grind
  have high (h : ℕ) (x y : ℤ) (mem : (x, y) ∈ S h ∨ (x=1 ∧ y=1))
      (k : ℕ) (hk : k=1 ∨ k=2) : ((k:ℤ) * x + j * y, j * x) ∈ S (h + k) := by
    have v : (x, y) ∈ (1, 1)::S h := by simpa [List.mem_cons, Prod.mk.injEq, or_comm] using mem
    have u : ((k:ℤ) * x + j * y, j * x) ∈ next k (S h) :=
      List.mem_flatMap.mpr ⟨(x, y), v, by simp⟩
    rcases hk with rfl|rfl
    · rw [succ]; simp_all
    · rw [show h + 2 = (h + 1) + 1 by omega, succ (h + 1), if_neg (by omega)]
      exact List.mem_append_right _ u
  obtain ⟨A, B, hA, hB, hval, h, x, y, u, hcost, hu, mem, ha, hb⟩ :=
    shadow p e m hm j hj rs pos short S (by simp [S, layers]) low high
  have memb : (x, y) ∈ S h := mem.elim id (fun bad => (ne bad.1).elim)
  have incl : ∀ a b : ℕ, a ≤ b → S a ⊆ S b := by
    intro a b hab
    induction hab with
    | refl => exact fun _ hm => hm
    | step _ ih => exact List.Subset.trans ih (extend _)
  have table : (S 4).all (fun v => decide ((v.1 - v.2).natAbs ∣ 1059118675701801114400)) = true := by
    rcases sign with rfl|rfl <;> decide
  have dv := of_decide_eq_true (List.all_eq_true.mp table _ (incl h 4 (by omega) memb))
  intro fixed
  rw [fixed] at hval
  have ab : A = B := by
    have : (A:ℚ) = B := (div_eq_one_iff_eq (by positivity)).mp hval.symm
    exact_mod_cast this
  have xy : (x:ZMod p) = (y:ZMod p) := mul_left_cancel₀ hu (ha.symm.trans (ab ▸ hb))
  have zero : ((x - y:ℤ):ZMod p) = 0 := by push_cast; rw [xy]; simp
  have hpd : (p:ℤ) ∣ x - y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  exact primeOK (dvd_trans (by simpa using Int.natAbs_dvd_natAbs.mpr hpd) dv)

/-- A pronic parameter with one factor equal to three times a prime power. -/
theorem threeTimesPower {b p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (form : b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e) (good : ¬ p ∣ 1059118675701801114400)
    (rs : List ℕ) (ne : rs ≠ []) (pos : ∀ r ∈ rs, 0 < r)
    (small : let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
             t.1 < b ∧ t.2 < b) :
    rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹+r / (b * (b + 1):ℕ)) 1 ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let q := p ^ e
  have hq : 0 < q := by exact pow_pos hp.pos _
  have zero : (q:ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    exact dvd_pow_self p (Nat.succ_ne_zero k)
  have hle : b ≤ 3 * q := by change b = 3 * q ∨ b + 1 = 3 * q at form; omega
  have counts := runCounts rs
  have w := weights rs q
  generalize rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0) = t at small counts w
  have short (r : ℕ) (mem : r ∈ rs) : r < 3 * q := by have := counts.2 r mem; omega
  have budget : (rs.map fun r => r / q).sum ≤ 4 := by
    have ht1 : t.1 / q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have ht2 : t.2 / q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega
  rcases form with f|f
  · have eqn : b * (b + 1) = p ^ e * (3 * (b + 1)) := by rw [f]; ring
    have eqm : ((3 * (b + 1):ℕ):ZMod p) = ((3:ℤ):ZMod p) := by
      change b = 3 * q at f
      rw [f]; push_cast; rw [zero]; ring
    rw [eqn]
    exact finiteShadow p e (3 * (b + 1)) (by positivity) 3 eqm (Or.inl rfl) rs ne pos short budget good
  · have eqn : b * (b + 1) = p ^ e * (3 * b) := by rw [f]; ring
    have hp' : 0 < b := by change b + 1 = 3 * q at f; omega
    have eqm : ((3 * b:ℕ):ZMod p) = ((-3:ℤ):ZMod p) := by
      change b + 1 = 3 * q at f
      have h := congrArg (fun i : ℕ => (i:ZMod p)) f
      push_cast at h ⊢
      rw [zero] at h
      linear_combination 3 * h
    rw [eqn]
    exact finiteShadow p e (3 * b) (by positivity) (-3) eqm (Or.inr rfl) rs ne pos short budget good

private theorem shortRuns (b : ℕ) (w : List Bool) (head : w.head? = some true)
    (len : w.length < 2 * (b + 1)) (flips : 3 ≤ w.count false)
    (bal : let c := w.foldl (fun (s : ℕ × ℕ) op => if op then (s.1 + 1, s.2) else s.swap) (0, 0)
           c.1 = c.2)
    (value : run (b * (b + 1)) w = 1) :
    ∃ rs : List ℕ, rs ≠ [] ∧ (∀ r ∈ rs, 0 < r) ∧
      (let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
       t.1 = t.2 ∧ t.1 < b ∧ t.2 < b) ∧
      rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹+r / (b * (b + 1):ℕ)) 1 = 1 := by
  let n := b * (b + 1)
  let c := w.foldl (fun (s : ℕ × ℕ) op => if op then (s.1 + 1, s.2) else s.swap) (0, 0)
  change c.1 = c.2 at bal
  obtain ⟨rs, f, pos, rep, ct⟩ := normalize n w
  let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
  change c = if f then t.swap else t at ct
  have hcount := wordCounts w 0 0
  change c.1 + c.2 = w.count true + 0 + 0 at hcount
  have hlen := List.count_false_add_count_true w
  have hs : t.1 = t.2 ∧ t.1 < b ∧ t.2 < b := by
    cases f <;> simp only [Bool.false_eq_true, if_false, if_true] at ct <;>
      rw [ct] at hcount bal <;> (try dsimp only [Prod.swap] at hcount bal) <;> omega
  have positive : 0 < w.count true := by
    cases w with
    | nil => simp at head
    | cons o os => cases o <;> simp_all
  have ne : rs ≠ [] := by
    rintro rfl
    cases f <;> simp [t] at ct <;> rw [ct] at hcount <;> simp at hcount <;> omega
  refine ⟨rs, ne, pos, hs, ?_⟩
  change w.foldl (fun x op => if op then x + 1 / (n:ℚ) else x⁻¹) 1 = 1 at value
  rw [value] at rep
  cases f <;> simpa [n] using rep.symm

/-- Coupling the residue calculation to the structural lemma of the parent
reduction excludes every shorter return for these parameters. -/
theorem familyLower (structural : OMA.R_oeis_a256174_R1.H1) {b p e : ℕ}
    (hb : 0 < b) (hp : p.Prime) (he : 0 < e) (form : b=3 * p ^ e ∨ b + 1=3 * p ^ e)
    (good : ¬ p ∣ 1059118675701801114400) (w : List Bool)
    (head : w.head? = some true) (value : run (b * (b + 1)) w = 1) : 2 * (b + 1) ≤ w.length := by
  by_contra! len
  obtain ⟨bal, flips, _⟩ := structural b hb w head len value
  obtain ⟨rs, ne, pos, hs, solved⟩ := shortRuns b w head len flips bal value
  exact threeTimesPower hp he form good rs ne pos hs.2 solved

/-- Cases with at most three intervening reciprocals in the positive-run representation. -/
def H1 : Prop := ∀ b : ℕ, 0 < b →
  (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
  (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400) →
  ∀ rs : List ℕ, rs ≠ [] → rs.length ≤ 4 → (∀ r ∈ rs, 0 < r) →
  let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
  t.1 = t.2 → t.1 < b → rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹+r / (b * (b + 1):ℕ)) 1 ≠ 1

/-- Cases with four or more intervening reciprocals after normalization. -/
def H2 : Prop := ∀ b : ℕ, 0 < b →
  (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
  (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400) →
  ∀ rs : List ℕ, 5 ≤ rs.length → (∀ r ∈ rs, 0 < r) →
  let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
  t.1 = t.2 → t.1 < b → rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹+r / (b * (b + 1):ℕ)) 1 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a256174_R1.H2 := by
  intro h1 h2 b hb w head len factors flips
  dsimp only
  intro bal same
  let n := b * (b + 1)
  have nh : 0 < n := by dsimp [n]; positivity
  obtain ⟨hden, value⟩ := wordValue n nh w 1 1 (by decide) (by decide)
  change (w.foldl (fun (s : ℕ × ℕ) op => if op then (n * s.1 + s.2, n * s.2) else s.swap) (1, 1)).1 =
    (w.foldl (fun (s : ℕ × ℕ) op => if op then (n * s.1 + s.2, n * s.2) else s.swap) (1, 1)).2 at same
  rw [same] at value
  have ret : run n w = 1 := by
    let d := (w.foldl (fun (s : ℕ × ℕ) op => if op then (n * s.1 + s.2, n * s.2) else s.swap) (1, 1)).2
    change 0 < d at hden
    change w.foldl (fun x op => if op then x + 1 / (n:ℚ) else x⁻¹) ((1:ℚ) / 1) = (d:ℚ) / d at value
    simpa [run, hden.ne'] using value
  obtain ⟨rs, ne, pos, hs, solved⟩ := shortRuns b w head len flips bal ret
  by_cases exceptional : ∀ p e : ℕ, p.Prime → 0 < e →
      b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400
  · by_cases few : rs.length ≤ 4
    · exact h1 b hb factors exceptional rs ne few pos hs.1 hs.2.1 solved
    · exact h2 b hb factors exceptional rs (by omega) pos hs.1 hs.2.1 solved
  · push Not at exceptional
    obtain ⟨p, e, hp, he, form, good⟩ := exceptional
    exact threeTimesPower hp he form good rs ne pos hs.2 solved

end OMA.R_oeis_a256174_R1_H2_R1
