import OMAStatements.S_oeis_a227877

/-! The counterexample at 335979 and the CRT enumeration of triangular
products are due to jleguina in #22284. Here the two-square obstruction is
certified by three gcds with squares of fixed products of primes congruent to
3 modulo 4. See `squareGCD`. -/

namespace OMA.S_oeis_a227877

/-! ## The statement -/



/-- The condition counted by `a n`, for the triple `(x, y, z)`. -/
def IsSol (n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ IsTriangular (x * y) ∧ IsTriangular (x * z) ∧
    (6 * y - 1).Prime ∧ (6 * z + 1).Prime

theorem a_eq_zero_of {n : ℕ} (h : ∀ x y z, ¬ IsSol n x y z) : a n = 0 := by
  have hset : {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      IsTriangular (t.1 * t.2.1) ∧ IsTriangular (t.1 * t.2.2) ∧
      (6 * t.2.1 - 1).Prime ∧ (6 * t.2.2 + 1).Prime} = ∅ := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact h x y z
  rw [a, hset, Set.ncard_empty]

theorem isTriangular_iff (t : ℕ) : IsTriangular t ↔ ∃ r, r * r = 8 * t + 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    have h := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    exact ⟨2 * k + 1, by nlinarith [h]⟩
  · rintro ⟨r, hr⟩
    have hodd : r % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · have : r * r % 2 = 0 := by rw [Nat.mul_mod, h]
        omega
      · exact h
    obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    refine ⟨k, ?_⟩
    have : k * (k + 1) = 2 * t := by nlinarith [hr]
    omega

/-- Every solution puts a lattice point on the circle `s² + r² = 8x(n - x) + 2`. -/
theorem circle {n x y z : ℕ} (h : IsSol n x y z) :
    ∃ s r : ℕ, 8 * x * (n - x) + 2 = s ^ 2 + r ^ 2 := by
  obtain ⟨-, -, -, hsum, hty, htz, -, -⟩ := h
  obtain ⟨s, hs⟩ := (isTriangular_iff _).mp hty
  obtain ⟨r, hr⟩ := (isTriangular_iff _).mp htz
  refine ⟨s, r, ?_⟩
  rw [show n - x = y + z by omega, sq, sq, hs, hr]
  ring

/-! ## Squares and primes -/

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hc) h

theorem blt_false_of_not {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hc) h

/-! The hot functions below call `Nat.add`, `Nat.mul`, ... directly: the kernel evaluates these on
literals at once, while `+`, `*`, ... first unfold their instances (about five times slower in a
measured loop). The proofs turn them back into notation with these lemmas. The hot loops are
written with `Nat.rec` and `List.rec`, which the kernel runs about twice as fast as the compiled
form of a recursive definition (measured). -/

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

def qrCheck (QRM : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => Nat.testBit QRM (k * k % 45045) && qrCheck QRM n (k + 1)

theorem qrCheck_spec (QRM : ℕ) : ∀ n k, qrCheck QRM n k = true →
    ∀ j, k ≤ j → j < k + n → Nat.testBit QRM (j * j % 45045) = true := by
  intro n
  induction n with
  | zero => intro k _ j h1 h2; omega
  | succ n ih =>
    intro k h j h1 h2
    simp only [qrCheck, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (k + 1) h.2 j (by omega) (by omega)

def isqF : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | fuel + 1, v, g => cond (Nat.blt ((g + v / g) / 2) g) (isqF fuel v ((g + v / g) / 2)) g

/-- A square root guess (Newton from `2 ^ 23`); `sqB` checks its result. -/
def isq (v : ℕ) : ℕ := isqF 40 v 8388608

def slowSq (v : ℕ) : Bool := (List.range (v + 1)).any (fun r => Nat.beq (r * r) v)

/-- `v` is a perfect square: a residue filter modulo 45045, then the guess `isq v` checked
exactly. (Two machine-word filters, modulo 64 and 63, measured slower and needed more memory.) -/
def sqB (QRM v : ℕ) : Bool :=
  Nat.testBit QRM (Nat.mod v 45045) &&
    cond (Nat.beq (isq v * isq v) v) true
      (cond (Nat.ble (isq v * isq v) v && Nat.blt v ((isq v + 1) * (isq v + 1))) false (slowSq v))

theorem sqB_iff {QRM : ℕ} (hQ : ∀ k, k < 45045 → Nat.testBit QRM (k * k % 45045) = true) (v : ℕ) :
    sqB QRM v = true ↔ ∃ r, r * r = v := by
  constructor
  · intro h
    simp only [sqB, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    by_cases h1 : isq v * isq v = v
    · exact ⟨isq v, h1⟩
    · rw [beq_false_of_ne h1, cond_false] at h
      by_cases h2 : (Nat.ble (isq v * isq v) v && Nat.blt v ((isq v + 1) * (isq v + 1))) = true
      · rw [h2, cond_true] at h
        exact absurd h (by simp)
      · rw [Bool.eq_false_iff.mpr h2, cond_false] at h
        simp only [slowSq, List.any_eq_true, List.mem_range, Nat.beq_eq] at h
        obtain ⟨r, -, hr⟩ := h
        exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    simp only [sqB, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [nmod, Nat.mul_mod]
      exact hQ _ (Nat.mod_lt _ (by norm_num))
    · by_cases h1 : isq (r * r) * isq (r * r) = r * r
      · rw [show Nat.beq (isq (r * r) * isq (r * r)) (r * r) = true from Nat.beq_eq.mpr h1, cond_true]
      · rw [beq_false_of_ne h1, cond_false]
        have h2 : (Nat.ble (isq (r * r) * isq (r * r)) (r * r) &&
            Nat.blt (r * r) ((isq (r * r) + 1) * (isq (r * r) + 1))) = false := by
          by_contra hc
          simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
          obtain ⟨hlo, hhi⟩ := hc
          have hs : isq (r * r) ≤ r := Nat.mul_self_le_mul_self_iff.mp hlo
          have hr : r < isq (r * r) + 1 := Nat.mul_self_lt_mul_self_iff.mp hhi
          exact h1 (by rw [show isq (r * r) = r by omega])
        rw [h2, cond_false]
        simp only [slowSq, List.any_eq_true, List.mem_range, Nat.beq_eq]
        exact ⟨r, by nlinarith, rfl⟩

def primeLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    cond (Nat.blt p (d * d)) true (cond (Nat.beq (p % d) 0) false (primeLoop p fuel (d + 1)))

/-- Trial division up to the square root. -/
def primeB (p : ℕ) : Bool := Nat.ble 2 p && primeLoop p p 2

theorem primeLoop_spec (p : ℕ) : ∀ fuel d, p < (d + fuel) * (d + fuel) →
    (primeLoop p fuel d = true ↔ ∀ e, d ≤ e → e * e ≤ p → p % e ≠ 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    rw [Nat.add_zero] at hd
    simp only [primeLoop]
    refine ⟨fun _ e he hep => ?_, fun _ => trivial⟩
    have : d * d ≤ e * e := Nat.mul_le_mul he he
    omega
  | succ fuel ih =>
    intro d hd
    simp only [primeLoop]
    by_cases h1 : p < d * d
    · rw [show Nat.blt p (d * d) = true from Nat.blt_eq.mpr h1, cond_true]
      refine ⟨fun _ e he hep => ?_, fun _ => rfl⟩
      have : d * d ≤ e * e := Nat.mul_le_mul he he
      omega
    · rw [blt_false_of_not h1, cond_false]
      by_cases h2 : p % d = 0
      · rw [show Nat.beq (p % d) 0 = true from Nat.beq_eq.mpr h2, cond_true]
        refine ⟨fun h => absurd h (by simp), fun h => absurd h2 (h d le_rfl (by omega))⟩
      · rw [beq_false_of_ne h2, cond_false,
          ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by ring]; exact hd)]
        constructor
        · intro h e he hep
          rcases Nat.eq_or_lt_of_le he with rfl | hlt
          · exact h2
          · exact h e hlt hep
        · intro h e he hep
          exact h e (by omega) hep

theorem primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  rw [primeB, Bool.and_eq_true, Nat.ble_eq, primeLoop_spec p p 2 (by nlinarith),
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => h m hm (Nat.le_sqrt.mp hms) (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun e he hep hmod => h e he (Nat.le_sqrt.mpr hep) (Nat.dvd_of_mod_eq_zero hmod)⟩

/-! ## The enumeration of `w = min(y, z)` for one `x`

`k` runs over the classes modulo `M = ∏ p^j` that `x ∣ T_k` forces (`p^j ∣ k` or `p^j ∣ k + 1` for
each prime power), and the leaf tests the partner `o = n - x - w` of `w = T_k / x`. -/

def tri (k : ℕ) : ℕ := Nat.div (Nat.mul k (Nat.add k 1)) 2

/-- If `x * o` is triangular for the partner `o = n - x - w`, neither role assignment has both
primes. -/
def leaf (QRM n x w : ℕ) : Bool :=
  cond (sqB QRM (Nat.add (Nat.mul 8 (Nat.mul x (Nat.sub (Nat.sub n x) w))) 1))
    (!(primeB (6 * w - 1) && primeB (6 * (n - x - w) + 1)) &&
      !(primeB (6 * (n - x - w) - 1) && primeB (6 * w + 1)))
    true

theorem leaf_spec {QRM : ℕ} (hQ : ∀ k, k < 45045 → Nat.testBit QRM (k * k % 45045) = true)
    {n x w : ℕ} (h : leaf QRM n x w = true) (ht : IsTriangular (x * (n - x - w))) :
    ¬ ((6 * w - 1).Prime ∧ (6 * (n - x - w) + 1).Prime) ∧
      ¬ ((6 * (n - x - w) - 1).Prime ∧ (6 * w + 1).Prime) := by
  have hs : sqB QRM (Nat.add (Nat.mul 8 (Nat.mul x (Nat.sub (Nat.sub n x) w))) 1) = true :=
    (sqB_iff hQ _).mpr ((isTriangular_iff _).mp ht)
  rw [leaf, hs, cond_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨hp1, hp2⟩
    rw [(primeB_iff _).mpr hp1, (primeB_iff _).mpr hp2] at h1
    exact absurd h1 (by simp)
  · rintro ⟨hp1, hp2⟩
    rw [(primeB_iff _).mpr hp1, (primeB_iff _).mpr hp2] at h2
    exact absurd h2 (by simp)

/-- Visits `k = c, c + M, c + 2M, ...` while `k(k+1) ≤ N`. -/
def stepOK (QRM n x M N fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih k => cond (Nat.blt N (Nat.mul k (Nat.add k 1))) true
      (leaf QRM n x (Nat.div (tri k) x) && ih (Nat.add k M))) fuel

theorem stepOK_spec {QRM n x M N : ℕ} : ∀ f c, stepOK QRM n x M N f c = true →
    ∀ t, (c + M * t) * (c + M * t + 1) ≤ N → leaf QRM n x (tri (c + M * t) / x) = true := by
  intro f
  induction f with
  | zero => intro c h; exact absurd (show false = true from h) (by decide)
  | succ f ih =>
    intro c h0 t hN
    have h : cond (Nat.blt N (c * (c + 1))) true
        (leaf QRM n x (tri c / x) && stepOK QRM n x M N f (c + M)) = true := h0
    by_cases hb : N < c * (c + 1)
    · have : c * (c + 1) ≤ (c + M * t) * (c + M * t + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [blt_false_of_not hb, cond_false, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    rcases t with _ | t
    · simpa using h0
    · have e : c + M * (t + 1) = (c + M) + M * t := by ring
      rw [e] at hN ⊢
      exact ih (c + M) hrest t hN

/-- `b ^ e % m` by squaring. -/
def powMod (m fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => Nat.mod acc m)
    (fun _ ih b e acc => cond (Nat.beq e 0) (Nat.mod acc m)
      (ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
        (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc))) fuel

/-- The class `≡ c (mod M)` and `≡ a (mod m)`, reduced modulo `M m`. -/
def crt1 (c M a m inv : ℕ) : ℕ :=
  Nat.mod (Nat.add c (Nat.mul M (Nat.mod (Nat.mul (Nat.mod (Nat.sub (Nat.add a m) (Nat.mod c m)) m)
    inv) m))) (Nat.mul M m)

theorem crt1_spec {c M a m inv : ℕ} (_hM : 0 < M) (hm : 0 < m) (ha : a < m)
    (hinv : M * inv % m = 1 % m) (hcop : Nat.Coprime M m) {k : ℕ} (hk1 : k % M = c % M)
    (hk2 : k % m = a) : k % (M * m) = crt1 c M a m inv := by
  show k % (M * m) = (c + M * (((a + m - c % m) % m) * inv % m)) % (M * m)
  set t := ((a + m - c % m) % m) * inv % m
  have h1 : c + M * t ≡ c [MOD M] := by
    show (c + M * t) % M = c % M
    rw [Nat.add_mul_mod_self_left]
  have h2 : c + M * t ≡ a [MOD m] := by
    have hcm := Nat.mod_lt c hm
    have e1 : M * t ≡ M * (((a + m - c % m) % m) * inv) [MOD m] :=
      Nat.ModEq.mul_left M (Nat.mod_modEq _ _)
    have e2 : M * (((a + m - c % m) % m) * inv) = ((a + m - c % m) % m) * (M * inv) := by ring
    have e3 : ((a + m - c % m) % m) * (M * inv) ≡ ((a + m - c % m) % m) * 1 [MOD m] :=
      Nat.ModEq.mul_left _ (by show M * inv % m = 1 % m; exact hinv)
    have e4 : ((a + m - c % m) % m) * 1 ≡ a + m - c % m [MOD m] := by
      rw [Nat.mul_one]; exact Nat.mod_modEq _ _
    have e5 : M * t ≡ a + m - c % m [MOD m] := by
      rw [e2] at e1; exact e1.trans (e3.trans e4)
    have e6 : c ≡ c % m [MOD m] := (Nat.mod_modEq _ _).symm
    have e7 : c + M * t ≡ c % m + (a + m - c % m) [MOD m] := Nat.ModEq.add e6 e5
    rw [show c % m + (a + m - c % m) = a + m * 1 by omega] at e7
    exact e7.trans (by show (a + m * 1) % m = a % m; rw [Nat.add_mul_mod_self_left])
  have hk : k ≡ c + M * t [MOD M * m] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨(show k ≡ c [MOD M] from hk1).trans h1.symm,
      (show k ≡ a [MOD m] from by rw [Nat.ModEq, hk2, Nat.mod_eq_of_lt ha]).trans h2.symm⟩
  exact hk

/-- An inverse of `M` modulo `p ^ j` (by Euler's theorem; `1` when `M = 1`). It is only a
candidate: `crtTree` checks `M * inv ≡ 1`. -/
def invOf (M p j : ℕ) : ℕ :=
  cond (Nat.beq M 1) 1
    (powMod (Nat.pow p j) 64 (Nat.mod M (Nat.pow p j))
      (Nat.sub (Nat.mul (Nat.pow p (Nat.sub j 1)) (Nat.sub p 1)) 1) 1)

theorem mod_pred_of_dvd_succ {k m : ℕ} (hm : 0 < m) (hd : m ∣ k + 1) : k % m = m - 1 := by
  have h1 : (k + 1) % m = 0 := Nat.mod_eq_zero_of_dvd hd
  have h2 := Nat.mod_lt k hm
  have hdm := Nat.mod_add_div k m
  have h3 : (k % m + 1 + m * (k / m)) % m = 0 := by
    rw [show k % m + 1 + m * (k / m) = k + 1 by omega]; exact h1
  rw [Nat.add_mul_mod_self_left] at h3
  rcases Nat.lt_or_ge (k % m + 1) m with h4 | h4
  · rw [Nat.mod_eq_of_lt h4] at h3; omega
  · omega

/-- Visits the classes of `k` modulo the prime powers `fl` (`p ^ j ∣ k` or `p ^ j ∣ k + 1`) depth
first, each CRT step checked, and steps every class modulo the full product. -/
def crtTree (QRM n x N : ℕ) (fl : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun c M => stepOK QRM n x M N n c)
    (fun e _ ih c M =>
      Nat.beq (Nat.mod (Nat.mul M (invOf M e.1 e.2)) (Nat.pow e.1 e.2)) 1 &&
        Nat.beq (Nat.gcd M (Nat.pow e.1 e.2)) 1 && Nat.ble 2 (Nat.pow e.1 e.2) &&
        ih (crt1 c M 0 (Nat.pow e.1 e.2) (invOf M e.1 e.2)) (Nat.mul M (Nat.pow e.1 e.2)) &&
        ih (crt1 c M (Nat.sub (Nat.pow e.1 e.2) 1) (Nat.pow e.1 e.2) (invOf M e.1 e.2))
          (Nat.mul M (Nat.pow e.1 e.2))) fl

theorem crtTree_spec {QRM n x N : ℕ} : ∀ (fl : List (ℕ × ℕ)) (c M : ℕ), 0 < M →
    crtTree QRM n x N fl c M = true →
    ∀ k, k % M = c → (∀ e ∈ fl, e.1 ^ e.2 ∣ k ∨ e.1 ^ e.2 ∣ k + 1) → k * (k + 1) ≤ N →
      leaf QRM n x (tri k / x) = true := by
  intro fl
  induction fl with
  | nil =>
    intro c M hM h0 k hk _ hN
    have h : stepOK QRM n x M N n c = true := h0
    have hkd : c + M * (k / M) = k := by rw [← hk]; exact Nat.mod_add_div k M
    have := stepOK_spec _ _ h (k / M) (by rw [hkd]; exact hN)
    rwa [hkd] at this
  | cons e rest ih =>
    intro c M hM h0 k hk hfl hN
    have h : (Nat.beq (M * invOf M e.1 e.2 % e.1 ^ e.2) 1 && Nat.beq (Nat.gcd M (e.1 ^ e.2)) 1 &&
        Nat.ble 2 (e.1 ^ e.2) &&
        crtTree QRM n x N rest (crt1 c M 0 (e.1 ^ e.2) (invOf M e.1 e.2)) (M * e.1 ^ e.2) &&
        crtTree QRM n x N rest (crt1 c M (e.1 ^ e.2 - 1) (e.1 ^ e.2) (invOf M e.1 e.2))
          (M * e.1 ^ e.2)) = true := h0
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hinv, hg⟩, hm2⟩, h1⟩, h2⟩ := h
    set m := e.1 ^ e.2 with hmdef
    set inv := invOf M e.1 e.2 with hinvdef
    have hm : 0 < m := by omega
    have hcop : Nat.Coprime M m := hg
    have hinv' : M * inv % m = 1 % m := by rw [hinv, Nat.mod_eq_of_lt (by omega)]
    have hkM : k % M = c % M := by rw [← hk, Nat.mod_mod]
    have hfl' : ∀ e' ∈ rest, e'.1 ^ e'.2 ∣ k ∨ e'.1 ^ e'.2 ∣ k + 1 :=
      fun e' he' => hfl e' (List.mem_cons_of_mem _ he')
    rcases hfl e (List.mem_cons_self ..) with hd | hd
    · exact ih _ (M * m) (Nat.mul_pos hM hm) h1 k
        (crt1_spec hM hm hm hinv' hcop hkM (Nat.mod_eq_zero_of_dvd hd)) hfl' hN
    · exact ih _ (M * m) (Nat.mul_pos hM hm) h2 k
        (crt1_spec hM hm (show m - 1 < m by omega) hinv' hcop hkM (mod_pred_of_dvd_succ hm hd))
        hfl' hN

/-! ## Trial division (a heuristic: every prime power it returns is checked) -/

def divOut (d fuel : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun m => (0, m))
    (fun _ ih m => cond (Nat.beq (Nat.mod m d) 0)
      (Nat.add (ih (Nat.div m d)).1 1, (ih (Nat.div m d)).2) (0, m)) fuel

/-- Divides `m` by the primes of `ps` that divide `g` (for `p = 2` the exponent is one more), and
stops once `g = 1`. -/
def tdivG (ps : List ℕ) : ℕ → ℕ → List (ℕ × ℕ) × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ) × ℕ) (fun m _ => ([], m))
    (fun p _ ih m g => cond (Nat.beq g 1) ([], m)
      (cond (Nat.beq (Nat.mod g p) 0)
        ((p, cond (Nat.beq p 2) (Nat.add (divOut p 30 m).1 1) (divOut p 30 m).1) ::
            (ih (divOut p 30 m).2 (Nat.div g p)).1,
          (ih (divOut p 30 m).2 (Nat.div g p)).2)
        (ih m g))) ps

/-- The primes below 70. -/
def smallP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

/-- The primes from 71 to 577. -/
def midP : List ℕ := [
  71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577]

/-- The product of the primes below 71. -/
def P67 : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67

/-- The product of the primes below 584 (`prime_dvd_P577` checks what the proofs use). -/
def P577 : ℕ :=
  151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246548986185390

/-- Bit `p` is set for the primes `p` below 71. -/
def SPM : ℕ := 150465415423185266860

theorem small_dvd_P67 : ∀ q, q < 71 → q.Prime → q ∣ P67 := by decide +kernel

theorem prime_dvd_P577 : ∀ q, q < 584 → primeB q = true → q ∣ P577 := by decide +kernel

theorem spm_prime : ∀ q, q < 71 → Nat.testBit SPM q = true → primeB q = true := by decide +kernel

/-- `m` is prime: `71 ≤ m < 584²` with no prime factor below 584, or `m < 71²` with none below 71. -/
def primeBig (m : ℕ) : Bool :=
  Nat.ble 71 m && Nat.blt m 341056 &&
    (Nat.beq (Nat.gcd m P577) 1 || (Nat.blt m 5041 && Nat.beq (Nat.gcd m P67) 1))

theorem primeBig_spec {m : ℕ} (h : primeBig m = true) : m.Prime := by
  simp only [primeBig, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h71, hlt⟩, hg⟩ := h
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hq := Nat.minFac_prime hm1
  have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hnp
  have hdvd := Nat.minFac_dvd m
  have hsq' : m.minFac * m.minFac ≤ m := by rw [← sq]; exact hsq
  rcases hg with hg | ⟨h5041, hg⟩
  · have h584 : m.minFac < 584 := by
      by_contra hc
      have := Nat.mul_le_mul (show 584 ≤ m.minFac by omega) (show 584 ≤ m.minFac by omega)
      omega
    have h1 := prime_dvd_P577 _ h584 ((primeB_iff _).mpr hq)
    have h2 : m.minFac ∣ Nat.gcd m P577 := Nat.dvd_gcd hdvd h1
    rw [hg] at h2
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_one h2)
  · by_cases hs : m.minFac < 71
    · have h1 := small_dvd_P67 _ hs hq
      have h2 : m.minFac ∣ Nat.gcd m P67 := Nat.dvd_gcd hdvd h1
      rw [hg] at h2
      exact hq.one_lt.ne' (Nat.eq_one_of_dvd_one h2)
    · have := Nat.mul_le_mul (show 71 ≤ m.minFac by omega) (show 71 ≤ m.minFac by omega)
      omega

/-- A primality check for the factors of `x < 341056`. -/
def primeQ (m : ℕ) : Bool := cond (Nat.blt m 71) (Nat.testBit SPM m) (primeBig m)

theorem primeQ_spec {m : ℕ} (h : primeQ m = true) : m.Prime := by
  unfold primeQ at h
  by_cases hs : m < 71
  · rw [show Nat.blt m 71 = true from Nat.blt_eq.mpr hs, cond_true] at h
    exact (primeB_iff _).mp (spm_prime m hs h)
  · rw [blt_false_of_not hs, cond_false] at h
    exact primeBig_spec h

/-- Prime powers for `x` (for `p = 2` the exponent is one more than in `x`), largest prime first. -/
def factorH (x : ℕ) : List (ℕ × ℕ) :=
  let s := tdivG smallP x (Nat.gcd x P67)
  cond (Nat.beq s.2 1) s.1
    (cond (primeQ s.2) ((s.2, 1) :: s.1)
      (let t := tdivG midP s.2 (Nat.gcd s.2 P577)
       t.1 ++ s.1 ++ cond (Nat.beq t.2 1) [] [(t.2, 1)]))

/-- A checked prime power for `x`: `p` prime, `j ≥ 1`, and `p^j ∣ 2x` (`p = 2`) or `p^j ∣ x`. -/
def ppOK (x : ℕ) (e : ℕ × ℕ) : Bool :=
  primeQ e.1 && Nat.ble 1 e.2 && Nat.beq (x % cond (Nat.beq e.1 2) (2 ^ (e.2 - 1)) (e.1 ^ e.2)) 0

theorem tri_two (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

theorem prime_pow_dvd_consec {p j k : ℕ} (hp : p.Prime) (h : p ^ j ∣ k * (k + 1)) :
    p ^ j ∣ k ∨ p ^ j ∣ k + 1 := by
  by_cases hk : p ∣ k
  · left
    have hk1 : ¬ p ∣ k + 1 := by
      intro h1
      have : p ∣ 1 := by
        have := Nat.dvd_sub h1 hk
        simpa using this
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)
    have hc : Nat.Coprime (p ^ j) (k + 1) :=
      Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk1)
    exact hc.dvd_of_dvd_mul_right h
  · right
    have hc : Nat.Coprime (p ^ j) k :=
      Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk)
    exact hc.dvd_of_dvd_mul_left h

theorem ppOK_spec {x : ℕ} {e : ℕ × ℕ} (h : ppOK x e = true) {k : ℕ} (hk : x ∣ tri k) :
    e.1 ^ e.2 ∣ k ∨ e.1 ^ e.2 ∣ k + 1 := by
  simp only [ppOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hpr, hj⟩, hdiv⟩ := h
  have hp : e.1.Prime := primeQ_spec hpr
  apply prime_pow_dvd_consec hp
  rw [← tri_two]
  by_cases h2 : e.1 = 2
  · rw [show Nat.beq e.1 2 = true from Nat.beq_eq.mpr h2, cond_true] at hdiv
    have hd : 2 ^ (e.2 - 1) ∣ tri k := dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) hk
    rw [h2, show e.2 = (e.2 - 1) + 1 by omega, pow_succ]
    rw [Nat.mul_comm]
    exact Nat.mul_dvd_mul_left 2 hd
  · rw [beq_false_of_ne h2, cond_false] at hdiv
    have hd : e.1 ^ e.2 ∣ tri k := dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) hk
    exact dvd_trans hd (Dvd.intro_left 2 rfl)

/-- The enumeration of `x`: checked prime powers, then the CRT classes and the stepping. -/
def enumOK (QRM n x : ℕ) : Bool :=
  (factorH x).all (ppOK x) && crtTree QRM n x (Nat.mul x (Nat.sub n x)) (factorH x) 0 1

/-- The core of the enumeration: for `w ≤ o`, `x + w + o = n` with `x * w` triangular, the leaf
at `w` is reached and passes. -/
theorem enumOK_leaf {QRM n x w o : ℕ} (h : enumOK QRM n x = true) (hw : 1 ≤ w) (hx : 1 ≤ x)
    (hwo : w ≤ o) (hsum : x + w + o = n) (htw : IsTriangular (x * w)) : leaf QRM n x w = true := by
  simp only [enumOK, nmul, nsub, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hall, htree⟩ := h
  obtain ⟨k, hk⟩ := htw
  have hk2 : x * w = tri k := hk
  have hxk : x ∣ tri k := ⟨w, by rw [← hk2]⟩
  have hkN : k * (k + 1) ≤ x * (n - x) := by
    rw [← tri_two, ← hk2, show n - x = w + o by omega]
    nlinarith
  have := crtTree_spec (factorH x) 0 1 one_pos htree k (Nat.mod_one k)
    (fun e he => ppOK_spec (hall e he) hxk) hkN
  rw [← hk2, Nat.mul_div_cancel_left w (by omega)] at this
  exact this

theorem enumOK_spec {QRM n x : ℕ}
    (hQ : ∀ k, k < 45045 → Nat.testBit QRM (k * k % 45045) = true)
    (h : enumOK QRM n x = true) : ∀ y z, ¬ IsSol n x y z := by
  intro y z hs
  obtain ⟨hx, hy, hz, hsum, hty, htz, hpy, hpz⟩ := hs
  by_cases hyz : y ≤ z
  · have hl := enumOK_leaf h hy hx hyz (by omega) hty
    have hz' : n - x - y = z := by omega
    have := leaf_spec hQ hl (by rw [hz']; exact htz)
    rw [hz'] at this
    exact this.1 ⟨hpy, hpz⟩
  · have hl := enumOK_leaf h hz hx (show z ≤ y by omega) (by omega) htz
    have hy' : n - x - z = y := by omega
    have := leaf_spec hQ hl (by rw [hy']; exact hty)
    rw [hy'] at this
    exact this.2 ⟨hpy, hpz⟩

/-! ## Covering the range of `x` with blocks of varying length -/

theorem range_of_block {n x0 len : ℕ} (h : ∀ j < len, ∀ y z, ¬ IsSol n (x0 + j) y z) :
    ∀ x, x0 ≤ x → x < x0 + len → ∀ y z, ¬ IsSol n x y z := by
  intro x h1 h2 y z
  have := h (x - x0) (by omega) y z
  rwa [show x0 + (x - x0) = x by omega] at this

theorem range_join {n a b c : ℕ} (h1 : ∀ x, a ≤ x → x < b → ∀ y z, ¬ IsSol n x y z)
    (h2 : ∀ x, b ≤ x → x < c → ∀ y z, ¬ IsSol n x y z) :
    ∀ x, a ≤ x → x < c → ∀ y z, ¬ IsSol n x y z := by
  intro x hx1 hx2
  by_cases hb : x < b
  · exact h1 x hx1 hb
  · exact h2 x (by omega) hx2

theorem no_sol_of_range {n c : ℕ} (hc : n ≤ c + 1)
    (h : ∀ x, 0 ≤ x → x < c → ∀ y z, ¬ IsSol n x y z) : ∀ x y z, ¬ IsSol n x y z := by
  intro x y z hs
  have hs' := hs
  obtain ⟨hx, hy, hz, hsum, -⟩ := hs'
  exact h x (Nat.zero_le _) (by omega) y z hs


/-! ## Quadratic residue filter for the remaining triangular-product search -/

/-- Since 45045 = 9 · 5 · 7 · 11 · 13, broadcast the square residues for each
prime power and intersect the five periodic masks. -/
private def repeatResidues (period bits : ℕ) : ℕ :=
  (((1 <<< 45045) - 1) / ((1 <<< period) - 1)) * bits

def QRM : ℕ :=
  repeatResidues 9 147 &&& repeatResidues 5 19 &&& repeatResidues 7 23 &&&
    repeatResidues 11 571 &&& repeatResidues 13 5659

theorem QRM_spec : ∀ k, k < 45045 → Nat.testBit QRM (k * k % 45045) = true :=
  fun k hk => qrCheck_spec QRM 45045 0 (by decide +kernel) k (Nat.zero_le _) (by omega)

private def D0 : ℕ := 0x86b2b77f185cf77af9f095ab69035a1cb9fca955e4b665f011db944a688178f05ed5dc963241480c3fc91c41a83e17854e998e658e9104b0fc7321c0ee97b7a7f5a393115533279f76727438e5bc1
private def D1 : ℕ := 0x18a7a4ed595dfa4375cf022e1498bf945179bc200d4e943d500a97484188c83e8d6295012892a3bc12ebb4759434115b0918ad0008e50328dd26c22f5e9e50d4f625f56fa7fb45be0b89dbdb5c5284cb1febe5647716fe77fd75d90dab4ca77874ef45a0495e6a859eede10e4161e18f568d303a0a20220cf058db4af519f3ad0b20d6ed0d6da1b2b31a234501d4a82951109118fc838dc15b200aa7dd1463f3360b12e7cdaa8807370d939dc652dcd51825e158b2c4a78115d2eb60c9e81
private def D2 : ℕ := 0xe14d55c98e0858d40fe1269d21a9248783ae877a053b8d8024dd2cde864ac154e331c573465785ca8f84678af82181f38c47fd7996b5428d954418a688066f03a38673ff8a7e4e4789eec3e12f2f3ed28dac670bd81bc2a391c92f882b91ca0542dab4625e769d67dbfb9ed8ec4814ce87ecaef261ec28d655393ac0a48d57045f63adb604e741c0faa217a8b38eec9e1c823a33140ff5d7eda3aeaf1fb1f1ec34aa860df926dedc7faf34c0558082b76d849a6fcc70e208b3b4af4581f6715daf3e6e9ede5dbb12b2bbba33490687b1869ae19c1329e1875a91a04782eaa3129ff6fcc5e703defddde856440c89898245f356a3b0a9debc56c551d7759da54952bd1817b690902e834c43f1ce9d3ed695e17f8f51455bd7ccea1403b23273958a60753153a6e9f03b2516f4a61c0b8f07c153e25dd161a5eba4ce5247e88dc06e40001077196ccbd596c1f1f9730b4d819db764eff7de62dfeb96da17d81c8fc29950879ab4fde00756faca8dfe3928deb5221e85c2a34fd02e6426583c3ae1c6aaf3796a729cc3ef56702b3a4682f325f8f669c8595035a0c2d195f2ffec59c4a734e34bfca158758cc6222407b2bd76f88e6243abdd63f16a34f7765d93bf060cddb9a3d9264ac50d87fd2eb528c92f4543f04982fc2e364c2c4e971c4af390c6406187678013ffe9eb37402e47fdee14bbb4d3db1fc8c77ecc4bd67cf43d8a82dded612b4797146796069b8b09c7378d44af20edc6e3d96b70c605f318e233f1edd8a63368e74cacf319e96ffc969bd9431a08e91ad89b97b1c7828e778e9261663bdcc0523e38081c2d487ba71a3ce2715e9a69afaa2e98ed0d3fafb2687a8264dfc6e16e05a6485d3d0c664e68124d5d139b1f6da8d3ec610dbfd105ed230884a452db53bfd5774aff0698a42c70d939254d644ace94a584e48080620dcf274316ae221f15b1e6025d9ccaa2c793feb6225e663c9509f8f39c69a9cfda512f5c9892777239fdc275244061e8ca8ffda737ce0820904e32b7782e63519b5aaed9bd239dad3e1386d382c434b96f02293e1b5c0055a31f73ae934a7b7d0f7e60f7fdeec9fbf5b555efa02d7af92193cf7a8111e4ff804f7d4a932c64c8a0176a8e904b1a0eb303d0fa134ce5db60ffc6162b98beca52df40566022fb80f9578e0bd8b0916db4274909b0d57417f382dfeb49183a700d01abe9293667ed99d575ca91957862df993a0641a35c40fac0b82afd18f286a6bca19bacd7117624b38d4e52298ccd2246a5058fc5693b16dd74fff2d9db1bf94533f34326ab5185832b13a5fee4662299beee9fe5c45d88c2c9c133f1fca2dd11d4453cd08c1b041b5ee52ce4abdb3b7d8792c7b24817eb818fbcf5471aaa4b5c87b6470115994c5a042b7e3ecfa989f90732e800361a20afb7a92b1e901f0a994f727ed98ad4a27ef56a1af5b1d32ccfe9eb50750bf579c6ed51dc14a15958509fc9f71cb6ee7d68814e3bfd3c8bd748b75e8164e430a53ee588eeb69d6a7d22de36d54a4ff7cce40fb4c7197898168d08c2afaa523a36014ff3cdfb87445403843c91e95fad87d4ab763d9cc1d3ad4a8abb7fcb96fddffb5fa4b3c045ef02ad67775c23543460bcc6af3786c1e6667d59d3e98510f4cad685628f737f525c65994a4a36b8c24fe1922738ab13eb0adb847316a69f8f1fd91372cd4e488c3a2f00bd4fbd0af48622e05b435f5e53845f4ca1a2c891acf49dbf870615025dc0a98747e06281b85015c8ce08994307c4aa4ca5f3ad210d447cd7d05aacac5740f9d43439b06330f452ab76a3770e39d06fe9273b2ac784966dfd713e2632612758d14d7a15a984476e8d742aa7983dbc1694700840d36fc97662aa04d8a2c73195d00c76dca6db6e2a7f9b0245264aed3290cb83178b57ce2bd3190cdbc4d78acb2131fea17f6677bc4a4243e6ad171403af97a7b8571fb259b9f9d28afbd362dac7c8e620ca8a26f7ae9e5dc4f04c710c75439f411bfce081b8c8c25ec912cc5227b82139e23c09268bb0ac65fe6549359dc57e85d5c0ba0237fd1b7650816e8b6f385b22e046076c8cf48774a2c729fdf18ad98001ae56fcdae2889602b6740b9367a2c43887198c39df66862d8c596794c56e04bbd05a38181bc657533ee23739f3f45231c31b7a49713738bdaa943043be36b968f3e864c68bdeb31da30683325087e9e4e89ba95438e66794f4918170396f5406a3808e7d0b3e8f81ce7ee1daac1b391c18f8fe8c8662ddb56199cec4312cc5364a78bafde7d1

private def possible (k : ℕ) : Bool :=
  Nat.beq k 1 || (Nat.blt (Nat.mod k 4) 2 && Nat.beq (Nat.mul k.sqrt k.sqrt) k)

private def allowed (m : ℕ) : Bool :=
  possible (Nat.gcd m D0) && possible (Nat.gcd m D1) && possible (Nat.gcd m D2)

private def scan (start count : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih =>
      let x := Nat.add start j
      let m := Nat.add (Nat.mul (Nat.mul 8 x) (Nat.sub 335979 x)) 2
      ((!allowed m) || (Nat.beq x 0) || (Nat.blt 335977 x) || enumOK QRM 335979 x) && ih) count
/-- A sum of two squares has square gcd with the square of every product of
primes congruent to 3 modulo 4. The exponents in the gcd are minima of even
numbers. Neither the number itself nor its cofactor needs to be factored. -/
private theorem squareGCD {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0)
    (hp : ∀ p ∈ d.primeFactors, p % 4 = 3)
    (h : ∃ a b, m = a ^ 2 + b ^ 2) : IsSquare (Nat.gcd m (d ^ 2)) := by
  let g := Nat.gcd m (d ^ 2)
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)).ne'
  change IsSquare g
  rw [Nat.prod_primeFactors_pow_factorization hg]
  apply Finset.isSquare_prod
  intro p hpg
  have pp := Nat.prime_of_mem_primeFactors hpg
  have pg := Nat.dvd_of_mem_primeFactors hpg
  have pm := dvd_trans pg (Nat.gcd_dvd_left m (d ^ 2))
  have pd := pp.dvd_of_dvd_pow (dvd_trans pg (Nat.gcd_dvd_right m (d ^ 2)))
  have hm' := Nat.eq_sq_add_sq_iff.mp h p (Nat.mem_primeFactors.mpr ⟨pp, pm, hm⟩)
    (hp p (Nat.mem_primeFactors.mpr ⟨pp, pd, hd⟩))
  rw [← Nat.factorization_def m pp] at hm'
  apply Even.isSquare_pow
  change Even ((m.gcd (d ^ 2)).factorization p)
  rw [Nat.factorization_gcd hm (pow_ne_zero 2 hd), Finsupp.inf_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rcases le_total (m.factorization p) (2 * d.factorization p) with hle | hle
  · rwa [inf_eq_left.mpr hle]
  · rw [inf_eq_right.mpr hle]
    exact ⟨_, two_mul _⟩
private def exponent (p : ℕ) : ℕ :=
  if p < 16 then 12 else if p < 128 then 5 else if p < 600 then 3 else 2

private def primePowerProduct (ps : List ℕ) : ℕ := (ps.map fun p => p ^ exponent p).prod

private theorem product_supported (ps : List ℕ)
    (h : ∀ q ∈ ps, q.Prime ∧ q % 4 = 3) :
    ∀ p ∈ (primePowerProduct ps).primeFactors, p % 4 = 3 := by
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  clear hp
  induction ps with
  | nil => simp [primePowerProduct] at hd; exact (pp.ne_one hd).elim
  | cons q qs ih =>
    change p ∣ q ^ exponent q * primePowerProduct qs at hd
    rcases pp.dvd_mul.mp hd with hq | ht
    · have e := (Nat.prime_dvd_prime_iff_eq pp (h q (by simp)).1).mp (pp.dvd_of_dvd_pow hq)
      exact e ▸ (h q (by simp)).2
    · exact ih (fun a ha => h a (by simp [ha])) ht

private theorem possible_of_square {k : ℕ} (h : IsSquare k) : possible k = true := by
  rcases h with ⟨r, rfl⟩
  have hm : (r * r) % 4 < 2 := by
    rw [Nat.mul_mod]
    have h := Nat.mod_lt r (by decide : 0 < 4)
    interval_cases v : r % 4 <;> decide
  rw [possible, Bool.or_eq_true]
  right
  apply Bool.and_eq_true_iff.mpr
  exact ⟨Nat.blt_eq.mpr hm, Nat.beq_eq.mpr (by simp)⟩


private def primes0 : List ℕ := [3, 7, 11, 19, 23, 31, 43, 59, 71, 79, 83]
private def primes1 : List ℕ := [103, 139, 151, 163, 179, 199, 211, 283, 331, 347, 431, 439, 443, 463, 467, 479, 487, 499, 607, 631, 643, 647, 659, 691, 719, 727, 743, 787, 823, 863, 883, 907, 911, 947]
private def primes2 : List ℕ := [1031, 1039, 1063, 1087, 1091, 1123, 1151, 1171, 1223, 1231, 1259, 1279, 1283, 1307, 1327, 1367, 1399, 1447, 1471, 1499, 1511, 1523, 1531, 1543, 1559, 1567, 1571, 1607, 1627, 1663, 1667, 1699, 1723, 1783, 1787, 1811, 1823, 1831, 1867, 1871, 1907, 1931, 1987, 1999, 2039, 2111, 2131, 2203, 2207, 2243, 2251, 2267, 2287, 2347, 2383, 2399, 2503, 2531, 2543, 2579, 2687, 2699, 2731, 2803, 2819, 2843, 2851, 2879, 2887, 2927, 2971, 3011, 3019, 3023, 3079, 3167, 3259, 3319, 3323, 3331, 3359, 3391, 3463, 3467, 3511, 3527, 3559, 3571, 3607, 3623, 3643, 3767, 3803, 3847, 3851, 3863, 3907, 3923, 3931, 3943, 3947, 4079, 4091, 4099, 4111, 4139, 4219, 4231, 4259, 4271, 4283, 4327, 4339, 4447, 4483, 4519, 4583, 4603, 4639, 4643, 4651, 4663, 4703, 4723, 4751, 4783, 4799, 4831, 4871, 4903, 4919, 4931, 4951, 4967, 4987, 5023, 5039, 5087, 5119, 5147, 5179, 5227, 5231, 5279, 5323, 5387, 5399, 5471, 5483, 5507, 5519, 5531, 5591, 5623, 5651, 5659, 5711, 5743, 5827, 5839, 5867, 5879, 5939, 6007, 6011, 6047, 6131, 6143, 6163, 6199, 6203, 6211, 6247, 6271, 6299, 6427, 6451, 6491, 6547, 6599, 6619, 6659, 6703, 6719, 6779, 6823, 6863, 6899, 6907, 6947, 6959, 6967, 7027, 7043, 7103, 7151, 7159, 7207, 7211, 7219, 7307, 7331, 7351, 7451, 7583, 7591, 7603, 7607, 7639, 7687, 7699, 7703, 7723, 7727, 7823, 7867, 7883, 7907, 7919, 7927, 7951, 7963, 8059, 8111, 8147, 8167, 8171, 8191, 8219, 8287, 8363, 8387, 8419, 8423, 8431, 8599, 8623, 8699, 8707, 8803, 8819, 8887, 8923, 8951, 8963, 8999, 9011, 9067, 9199, 9227, 9239, 9319, 9323, 9371, 9403, 9463, 9479, 9491, 9539, 9551, 9587, 9619, 9631, 9643, 9767, 9787, 9907, 9931]

private theorem bank_sound (d : ℕ) (ps : List ℕ)
    (hp : ∀ q ∈ ps, q.Prime ∧ q % 4 = 3)
    (hd : primePowerProduct ps ≠ 0) (heq : d = primePowerProduct ps ^ 2)
    {m : ℕ} (hm : 0 < m) (h : ∃ a b, m = a ^ 2 + b ^ 2) :
    possible (Nat.gcd m d) = true := by
  rw [heq]
  exact possible_of_square (squareGCD hm.ne' hd (product_supported ps hp) h)

private theorem bank_primes (ps : List ℕ)
    (h : ps.all (fun q => primeQ q && Nat.beq (q % 4) 3) = true) :
    ∀ q ∈ ps, q.Prime ∧ q % 4 = 3 := by
  intro q hq
  obtain ⟨p, r⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h q hq)
  exact ⟨primeQ_spec p, Nat.beq_eq.mp r⟩

set_option maxHeartbeats 0 in
private theorem allowed_of_circle {m : ℕ} (h : ∃ a b, m = a ^ 2 + b ^ 2) (hm : 0 < m) :
    allowed m = true := by
  simp only [allowed, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact bank_sound D0 primes0 (bank_primes _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) hm h
  · exact bank_sound D1 primes1 (bank_primes _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) hm h
  · exact bank_sound D2 primes2 (bank_primes _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) hm h
private theorem block (start len : ℕ) (h : scan start len = true) :
    ∀ j < len, ∀ y z, ¬ IsSol 335979 (start+j) y z := by
  induction len with
  | zero => omega
  | succ len ih =>
    change (((!allowed _) || Nat.beq (start+len) 0 || Nat.blt 335977 (start+len) ||
      enumOK QRM 335979 (start+len)) && scan start len) = true at h
    have ⟨last, rest⟩ := Bool.and_eq_true_iff.mp h
    intro j hj y z hs
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · exact ih rest j hlt y z hs
    have copy := hs
    obtain ⟨hx, hy, hz, hsum, _⟩ := copy
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at last
    rcases last with ((notgood | hz0) | hbig) | verified
    · have := allowed_of_circle (circle hs) (by positivity)
      exact Bool.noConfusion (notgood.symm.trans this)
    · omega
    · omega
    · exact enumOK_spec QRM_spec verified y z hs

set_option maxHeartbeats 0 in
private def batch0 : PLift (scan 0 256 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch1 : PLift (scan 256 512 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch2 : PLift (scan 768 768 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch3 : PLift (scan 1536 1024 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch4 : PLift (scan 2560 1280 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch5 : PLift (scan 3840 1280 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch6 : PLift (scan 5120 1536 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch7 : PLift (scan 6656 1792 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch8 : PLift (scan 8448 2048 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch9 : PLift (scan 10496 2304 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch10 : PLift (scan 12800 2304 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch11 : PLift (scan 15104 2560 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch12 : PLift (scan 17664 2816 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch13 : PLift (scan 20480 3072 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch14 : PLift (scan 23552 3328 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch15 : PLift (scan 26880 3328 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch16 : PLift (scan 30208 3584 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch17 : PLift (scan 33792 3584 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch18 : PLift (scan 37376 4352 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch19 : PLift (scan 41728 4096 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch20 : PLift (scan 45824 4608 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch21 : PLift (scan 50432 4352 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch22 : PLift (scan 54784 4864 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch23 : PLift (scan 59648 4864 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch24 : PLift (scan 64512 5376 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch25 : PLift (scan 69888 5888 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch26 : PLift (scan 75776 5888 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch27 : PLift (scan 81664 6400 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch28 : PLift (scan 88064 6656 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch29 : PLift (scan 94720 6912 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch30 : PLift (scan 101632 6912 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch31 : PLift (scan 108544 7168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch32 : PLift (scan 115712 7680 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch33 : PLift (scan 123392 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch34 : PLift (scan 131584 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch35 : PLift (scan 139776 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch36 : PLift (scan 147968 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch37 : PLift (scan 156160 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch38 : PLift (scan 164352 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch39 : PLift (scan 172544 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch40 : PLift (scan 180736 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch41 : PLift (scan 188928 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch42 : PLift (scan 197120 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch43 : PLift (scan 205312 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch44 : PLift (scan 213504 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch45 : PLift (scan 221696 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch46 : PLift (scan 229888 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch47 : PLift (scan 238080 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch48 : PLift (scan 246272 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch49 : PLift (scan 254464 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch50 : PLift (scan 262656 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch51 : PLift (scan 270848 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch52 : PLift (scan 279040 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch53 : PLift (scan 287232 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch54 : PLift (scan 295424 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch55 : PLift (scan 303616 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch56 : PLift (scan 311808 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch57 : PLift (scan 320000 8192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def batch58 : PLift (scan 328192 7936 = true) := ⟨by decide +kernel⟩

theorem no_sol : ∀ x y z, ¬ IsSol 335979 x y z := by
  have r0 := range_of_block (block _ _ batch0.down)
  have r1 := range_join r0 (range_of_block (block _ _ batch1.down))
  have r2 := range_join r1 (range_of_block (block _ _ batch2.down))
  have r3 := range_join r2 (range_of_block (block _ _ batch3.down))
  have r4 := range_join r3 (range_of_block (block _ _ batch4.down))
  have r5 := range_join r4 (range_of_block (block _ _ batch5.down))
  have r6 := range_join r5 (range_of_block (block _ _ batch6.down))
  have r7 := range_join r6 (range_of_block (block _ _ batch7.down))
  have r8 := range_join r7 (range_of_block (block _ _ batch8.down))
  have r9 := range_join r8 (range_of_block (block _ _ batch9.down))
  have r10 := range_join r9 (range_of_block (block _ _ batch10.down))
  have r11 := range_join r10 (range_of_block (block _ _ batch11.down))
  have r12 := range_join r11 (range_of_block (block _ _ batch12.down))
  have r13 := range_join r12 (range_of_block (block _ _ batch13.down))
  have r14 := range_join r13 (range_of_block (block _ _ batch14.down))
  have r15 := range_join r14 (range_of_block (block _ _ batch15.down))
  have r16 := range_join r15 (range_of_block (block _ _ batch16.down))
  have r17 := range_join r16 (range_of_block (block _ _ batch17.down))
  have r18 := range_join r17 (range_of_block (block _ _ batch18.down))
  have r19 := range_join r18 (range_of_block (block _ _ batch19.down))
  have r20 := range_join r19 (range_of_block (block _ _ batch20.down))
  have r21 := range_join r20 (range_of_block (block _ _ batch21.down))
  have r22 := range_join r21 (range_of_block (block _ _ batch22.down))
  have r23 := range_join r22 (range_of_block (block _ _ batch23.down))
  have r24 := range_join r23 (range_of_block (block _ _ batch24.down))
  have r25 := range_join r24 (range_of_block (block _ _ batch25.down))
  have r26 := range_join r25 (range_of_block (block _ _ batch26.down))
  have r27 := range_join r26 (range_of_block (block _ _ batch27.down))
  have r28 := range_join r27 (range_of_block (block _ _ batch28.down))
  have r29 := range_join r28 (range_of_block (block _ _ batch29.down))
  have r30 := range_join r29 (range_of_block (block _ _ batch30.down))
  have r31 := range_join r30 (range_of_block (block _ _ batch31.down))
  have r32 := range_join r31 (range_of_block (block _ _ batch32.down))
  have r33 := range_join r32 (range_of_block (block _ _ batch33.down))
  have r34 := range_join r33 (range_of_block (block _ _ batch34.down))
  have r35 := range_join r34 (range_of_block (block _ _ batch35.down))
  have r36 := range_join r35 (range_of_block (block _ _ batch36.down))
  have r37 := range_join r36 (range_of_block (block _ _ batch37.down))
  have r38 := range_join r37 (range_of_block (block _ _ batch38.down))
  have r39 := range_join r38 (range_of_block (block _ _ batch39.down))
  have r40 := range_join r39 (range_of_block (block _ _ batch40.down))
  have r41 := range_join r40 (range_of_block (block _ _ batch41.down))
  have r42 := range_join r41 (range_of_block (block _ _ batch42.down))
  have r43 := range_join r42 (range_of_block (block _ _ batch43.down))
  have r44 := range_join r43 (range_of_block (block _ _ batch44.down))
  have r45 := range_join r44 (range_of_block (block _ _ batch45.down))
  have r46 := range_join r45 (range_of_block (block _ _ batch46.down))
  have r47 := range_join r46 (range_of_block (block _ _ batch47.down))
  have r48 := range_join r47 (range_of_block (block _ _ batch48.down))
  have r49 := range_join r48 (range_of_block (block _ _ batch49.down))
  have r50 := range_join r49 (range_of_block (block _ _ batch50.down))
  have r51 := range_join r50 (range_of_block (block _ _ batch51.down))
  have r52 := range_join r51 (range_of_block (block _ _ batch52.down))
  have r53 := range_join r52 (range_of_block (block _ _ batch53.down))
  have r54 := range_join r53 (range_of_block (block _ _ batch54.down))
  have r55 := range_join r54 (range_of_block (block _ _ batch55.down))
  have r56 := range_join r55 (range_of_block (block _ _ batch56.down))
  have r57 := range_join r56 (range_of_block (block _ _ batch57.down))
  have r58 := range_join r57 (range_of_block (block _ _ batch58.down))
  exact no_sol_of_range (by norm_num) r58

theorem a_335979 : a 335979 = 0 := a_eq_zero_of no_sol

/-- Sun's conjecture `a n > 0` for all `n > 4` is false. -/
theorem disproof : ¬ ∀ n : ℕ, 4 < n → 0 < a n := by
  intro h
  have := h 335979 (by norm_num)
  rw [a_335979] at this
  exact lt_irrefl 0 this

end OMA.S_oeis_a227877

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227877.main) :=
  OMA.S_oeis_a227877.disproof
