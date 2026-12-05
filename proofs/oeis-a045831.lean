import OMAStatements.S_oeis_a045831
import Mathlib

namespace OMA.S_oeis_a045831

/-!
# Proof of OEIS A045831

We prove that for every `k : ℕ`,
`thetaCoefficient k = if k % 8 = 5 then 24 * a ((k - 5) / 8) else 0`.

1. A triple `(x, y, z) : ℤ × ℤ × ℤ` satisfies `sodaliteVertex (x, y, z)` iff
   one coordinate is odd, one is `≡ 0 (mod 4)`, and one is `≡ 2 (mod 4)`.
2. Consequently, `x^2 + y^2 + z^2 ≡ 5 (mod 8)` for every sodalite vertex,
   so `thetaCoefficient k = 0` whenever `k % 8 ≠ 5`.
3. When `k = 8 * n + 5`, we construct an explicit bijection
   `(Fin 3 × Bool × Bool × Bool) × T n ≃ S (8 * n + 5)`,
   yielding `thetaCoefficient (8 * n + 5) = 24 * a n`.
-/

private lemma two_mul_triangular (m : ℕ) : 2 * triangular m = m * (m + 1) := by
  unfold triangular
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

private lemma eight_mul_triangular_add_one (m : ℕ) :
    8 * (triangular m : ℤ) + 1 = (2 * (m : ℤ) + 1) ^ 2 := by
  have h : (2 : ℤ) * (triangular m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_triangular m
  have hsq : (2 * (m : ℤ) + 1) ^ 2 = 4 * ((m : ℤ) * ((m : ℤ) + 1)) + 1 := by ring
  rw [hsq, ← h]
  ring

private def signedOdd (s : Bool) (m : ℕ) : ℤ :=
  if s then 2 * (m : ℤ) + 1 else -(2 * (m : ℤ) + 1)

private def signOf (x : ℤ) : Bool := decide (0 ≤ x)

private def idxOf (x : ℤ) : ℕ := (x.natAbs - 1) / 2

private lemma signedOdd_sq (s : Bool) (m : ℕ) :
    (signedOdd s m) ^ 2 = 8 * (triangular m : ℤ) + 1 := by
  cases s
  · simp only [signedOdd, Bool.false_eq_true, ↓reduceIte, neg_sq]
    exact (eight_mul_triangular_add_one m).symm
  · simp only [signedOdd, ↓reduceIte]
    exact (eight_mul_triangular_add_one m).symm

private lemma signedOdd_mod_two (s : Bool) (m : ℕ) : signedOdd s m % 2 = 1 := by
  cases s
  · simp only [signedOdd, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [signedOdd, ↓reduceIte]
    omega

private lemma signOf_signedOdd (s : Bool) (m : ℕ) : signOf (signedOdd s m) = s := by
  cases s
  · simp only [signedOdd, signOf, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    omega
  · simp only [signedOdd, signOf, ↓reduceIte, decide_eq_true_eq]
    omega

private lemma idxOf_signedOdd (s : Bool) (m : ℕ) : idxOf (signedOdd s m) = m := by
  cases s
  · simp only [signedOdd, idxOf, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [signedOdd, idxOf, ↓reduceIte]
    omega

private lemma signedOdd_signOf_idxOf {x : ℤ} (hx : x % 2 = 1) :
    signedOdd (signOf x) (idxOf x) = x := by
  unfold signedOdd signOf idxOf
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    omega
  · simp only [decide_eq_true_eq] at h
    omega

private def evenPairMod4 (b c : ℤ) : Prop :=
  (b % 4 = 0 ∧ c % 4 = 2) ∨ (b % 4 = 2 ∧ c % 4 = 0)

private lemma pairAllowed_iff (x y : ℤ) :
    pairAllowed x y ↔
      (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1) ∨ evenPairMod4 x y := by
  unfold pairAllowed evenPairMod4
  omega

private lemma evenPairMod4_symm {a b : ℤ} : evenPairMod4 a b ↔ evenPairMod4 b a := by
  unfold evenPairMod4
  tauto

private lemma not_evenPairMod4_of_odd_left {a b : ℤ} (ha : a % 2 = 1) : ¬ evenPairMod4 a b := by
  unfold evenPairMod4
  omega

private lemma not_evenPairMod4_of_odd_right {a b : ℤ} (hb : b % 2 = 1) : ¬ evenPairMod4 a b := by
  unfold evenPairMod4
  omega

private lemma sodaliteVertex_iff (x y z : ℤ) :
    sodaliteVertex (x, y, z) ↔
      (x % 2 = 1 ∧ evenPairMod4 y z) ∨
      (y % 2 = 1 ∧ evenPairMod4 x z) ∨
      (z % 2 = 1 ∧ evenPairMod4 x y) := by
  unfold sodaliteVertex
  dsimp only
  rw [pairAllowed_iff, pairAllowed_iff, pairAllowed_iff]
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · simp only [hx, hy, hz, zero_ne_one, false_and, and_false, false_or, iff_false]
    rintro ⟨hxy, hyz, hzx⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hyz with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hzx with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      omega
  · simp [hx, hy, hz]
  · simp [hx, hy, hz, evenPairMod4_symm]
  · simp [hx, hy, hz, not_evenPairMod4_of_odd_left hy,
      not_evenPairMod4_of_odd_right hy, not_evenPairMod4_of_odd_right hz]
  · simp [hx, hy, hz]
  · simp [hx, hy, hz, not_evenPairMod4_of_odd_left hx, not_evenPairMod4_of_odd_left hz,
      not_evenPairMod4_of_odd_right hz]
  · simp [hx, hy, hz, not_evenPairMod4_of_odd_left hx, not_evenPairMod4_of_odd_left hy]
  · simp [hx, hy, hz, not_evenPairMod4_of_odd_left hx, not_evenPairMod4_of_odd_left hy,
      not_evenPairMod4_of_odd_left hz]

private lemma sq_mod_eight_of_odd (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h : x = 4 * (x / 4) + x % 4 := by omega
  have hr : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases hr with hr | hr
  · rw [h, hr]; ring_nf; omega
  · rw [h, hr]; ring_nf; omega

private lemma sq_mod_eight_of_mod_four_zero (x : ℤ) (hx : x % 4 = 0) : x ^ 2 % 8 = 0 := by
  have h : x = 4 * (x / 4) := by omega
  rw [h]; ring_nf; omega

private lemma sq_mod_eight_of_mod_four_two (x : ℤ) (hx : x % 4 = 2) : x ^ 2 % 8 = 4 := by
  have h : x = 4 * (x / 4) + 2 := by omega
  rw [h]; ring_nf; omega

private lemma sum_sq_mod_eight_of_sodalite {x y z : ℤ} (h : sodaliteVertex (x, y, z)) :
    (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 5 := by
  rw [sodaliteVertex_iff] at h
  rcases h with ⟨hx, ⟨hy, hz⟩ | ⟨hy, hz⟩⟩ | ⟨hy, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ | ⟨hz, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · have := sq_mod_eight_of_odd x hx
    have := sq_mod_eight_of_mod_four_zero y hy
    have := sq_mod_eight_of_mod_four_two z hz
    omega
  · have := sq_mod_eight_of_odd x hx
    have := sq_mod_eight_of_mod_four_two y hy
    have := sq_mod_eight_of_mod_four_zero z hz
    omega
  · have := sq_mod_eight_of_odd y hy
    have := sq_mod_eight_of_mod_four_zero x hx
    have := sq_mod_eight_of_mod_four_two z hz
    omega
  · have := sq_mod_eight_of_odd y hy
    have := sq_mod_eight_of_mod_four_two x hx
    have := sq_mod_eight_of_mod_four_zero z hz
    omega
  · have := sq_mod_eight_of_odd z hz
    have := sq_mod_eight_of_mod_four_zero x hx
    have := sq_mod_eight_of_mod_four_two y hy
    omega
  · have := sq_mod_eight_of_odd z hz
    have := sq_mod_eight_of_mod_four_two x hx
    have := sq_mod_eight_of_mod_four_zero y hy
    omega

private lemma thetaCoefficient_eq_zero_of_mod_ne {k : ℕ} (hk : k % 8 ≠ 5) :
    thetaCoefficient k = 0 := by
  unfold thetaCoefficient
  have hempty :
      {p : ℤ × ℤ × ℤ | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)} = ∅ := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs hsum
    have hmod := sum_sq_mod_eight_of_sodalite hs
    omega
  rw [hempty, Set.ncard_empty]

private def triSet (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p : ℕ × ℕ × ℕ | triangular p.1 + 2 * triangular p.2.1 + 2 * triangular p.2.2 = n}

private def sodSet (k : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p : ℤ × ℤ × ℤ | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)}

private def place (idx : Fin 3) (a1 a2 a3 : ℤ) : ℤ × ℤ × ℤ :=
  match idx with
  | ⟨0, _⟩ => (a1, a2, a3)
  | ⟨1, _⟩ => (a2, a1, a3)
  | ⟨2, _⟩ => (a2, a3, a1)

private def fwdRaw (cfg : Fin 3 × Bool × Bool × Bool) (p : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  let (idx, s1, s2, s3) := cfg
  let (u, v, w) := p
  let X := signedOdd s1 u
  let Y := signedOdd s2 v
  let Z := signedOdd s3 w
  place idx X (Y + Z) (Y - Z)

private def bwdRaw (p : ℤ × ℤ × ℤ) : (Fin 3 × Bool × Bool × Bool) × (ℕ × ℕ × ℕ) :=
  let (x, y, z) := p
  let (idx, a1, a2, a3) : Fin 3 × ℤ × ℤ × ℤ :=
    if x % 2 = 1 then (0, x, y, z)
    else if y % 2 = 1 then (1, y, x, z)
    else (2, z, x, y)
  let X := a1
  let Y := (a2 + a3) / 2
  let Z := (a2 - a3) / 2
  ((idx, signOf X, signOf Y, signOf Z), (idxOf X, idxOf Y, idxOf Z))

private lemma evenPairMod4_add_sub {Y Z : ℤ} (hY : Y % 2 = 1) (hZ : Z % 2 = 1) :
    evenPairMod4 (Y + Z) (Y - Z) := by
  unfold evenPairMod4
  omega

private lemma fwdRaw_mem {n : ℕ} (cfg : Fin 3 × Bool × Bool × Bool)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ triSet n) :
    fwdRaw cfg p ∈ sodSet (8 * n + 5) := by
  rcases cfg with ⟨idx, s1, s2, s3⟩
  rcases p with ⟨u, v, w⟩
  simp only [triSet, Set.mem_ofPred_eq] at hp
  simp only [sodSet, Set.mem_ofPred_eq, fwdRaw]
  set X := signedOdd s1 u
  set Y := signedOdd s2 v
  set Z := signedOdd s3 w
  have hX : X % 2 = 1 := signedOdd_mod_two s1 u
  have hY : Y % 2 = 1 := signedOdd_mod_two s2 v
  have hZ : Z % 2 = 1 := signedOdd_mod_two s3 w
  have heven : evenPairMod4 (Y + Z) (Y - Z) := evenPairMod4_add_sub hY hZ
  have hsum : X ^ 2 + (Y + Z) ^ 2 + (Y - Z) ^ 2 = ((8 * n + 5 : ℕ) : ℤ) := by
    have hsq : X ^ 2 + (Y + Z) ^ 2 + (Y - Z) ^ 2 = X ^ 2 + 2 * Y ^ 2 + 2 * Z ^ 2 := by ring
    rw [hsq, signedOdd_sq s1 u, signedOdd_sq s2 v, signedOdd_sq s3 w]
    have hpi : (triangular u : ℤ) + 2 * (triangular v : ℤ) + 2 * (triangular w : ℤ) = (n : ℤ) := by
      exact_mod_cast hp
    push_cast
    linarith
  fin_cases idx
  · refine ⟨?_, hsum⟩
    rw [place, sodaliteVertex_iff]
    exact Or.inl ⟨hX, heven⟩
  · refine ⟨?_, ?_⟩
    · rw [place, sodaliteVertex_iff]
      exact Or.inr (Or.inl ⟨hX, heven⟩)
    · simp only [place]
      linarith
  · refine ⟨?_, ?_⟩
    · rw [place, sodaliteVertex_iff]
      exact Or.inr (Or.inr ⟨hX, heven⟩)
    · simp only [place]
      linarith

private lemma bwdRaw_mem {n : ℕ} {p : ℤ × ℤ × ℤ} (hp : p ∈ sodSet (8 * n + 5)) :
    (bwdRaw p).2 ∈ triSet n := by
  rcases p with ⟨x, y, z⟩
  simp only [sodSet, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hsod, hsum⟩
  rw [sodaliteVertex_iff] at hsod
  simp only [triSet, Set.mem_ofPred_eq, bwdRaw]
  have step : ∀ a1 a2 a3 : ℤ,
      a1 % 2 = 1 → evenPairMod4 a2 a3 → a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = ((8 * n + 5 : ℕ) : ℤ) →
      triangular (idxOf a1) + 2 * triangular (idxOf ((a2 + a3) / 2)) +
        2 * triangular (idxOf ((a2 - a3) / 2)) = n := by
    intro a1 a2 a3 ha1 ha23 hasum
    have hY_odd : ((a2 + a3) / 2) % 2 = 1 := by unfold evenPairMod4 at ha23; omega
    have hZ_odd : ((a2 - a3) / 2) % 2 = 1 := by unfold evenPairMod4 at ha23; omega
    have hYZ_add : (a2 + a3) / 2 + (a2 - a3) / 2 = a2 := by unfold evenPairMod4 at ha23; omega
    have hYZ_sub : (a2 + a3) / 2 - (a2 - a3) / 2 = a3 := by unfold evenPairMod4 at ha23; omega
    have h1 : 8 * (triangular (idxOf a1) : ℤ) + 1 = a1 ^ 2 := by
      rw [← signedOdd_sq (signOf a1) (idxOf a1), signedOdd_signOf_idxOf ha1]
    have h2 : 8 * (triangular (idxOf ((a2 + a3) / 2)) : ℤ) + 1 = ((a2 + a3) / 2) ^ 2 := by
      rw [← signedOdd_sq (signOf ((a2 + a3) / 2)) (idxOf ((a2 + a3) / 2)),
        signedOdd_signOf_idxOf hY_odd]
    have h3 : 8 * (triangular (idxOf ((a2 - a3) / 2)) : ℤ) + 1 = ((a2 - a3) / 2) ^ 2 := by
      rw [← signedOdd_sq (signOf ((a2 - a3) / 2)) (idxOf ((a2 - a3) / 2)),
        signedOdd_signOf_idxOf hZ_odd]
    have hsq : a1 ^ 2 + 2 * ((a2 + a3) / 2) ^ 2 + 2 * ((a2 - a3) / 2) ^ 2 =
        a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
      calc
        a1 ^ 2 + 2 * ((a2 + a3) / 2) ^ 2 + 2 * ((a2 - a3) / 2) ^ 2
            = a1 ^ 2 + ((a2 + a3) / 2 + (a2 - a3) / 2) ^ 2 +
                ((a2 + a3) / 2 - (a2 - a3) / 2) ^ 2 := by ring
        _ = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by rw [hYZ_add, hYZ_sub]
    have hz : (8 : ℤ) * ((triangular (idxOf a1) + 2 * triangular (idxOf ((a2 + a3) / 2)) +
        2 * triangular (idxOf ((a2 - a3) / 2)) : ℕ) : ℤ) + 5 = ((8 * n + 5 : ℕ) : ℤ) := by
      push_cast at hasum ⊢
      linarith
    omega
  by_cases hx : x % 2 = 1
  · have hyz : evenPairMod4 y z := by
      rcases hsod with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · unfold evenPairMod4 at h; omega
      · unfold evenPairMod4 at h; omega
    simp only [hx, ↓reduceIte]
    exact step x y z hx hyz hsum
  · by_cases hy : y % 2 = 1
    · have hxz : evenPairMod4 x z := by
        rcases hsod with ⟨h1, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h1 hx
        · exact h
        · unfold evenPairMod4 at h; omega
      simp only [hx, hy, ↓reduceIte]
      exact step y x z hy hxz (by linarith)
    · have hzx : z % 2 = 1 ∧ evenPairMod4 x y := by
        rcases hsod with ⟨h1, _⟩ | ⟨h1, _⟩ | h
        · exact absurd h1 hx
        · exact absurd h1 hy
        · exact h
      simp only [hx, hy, ↓reduceIte]
      exact step z x y hzx.1 hzx.2 (by linarith)

private lemma bwdRaw_fwdRaw (cfg : Fin 3 × Bool × Bool × Bool) (p : ℕ × ℕ × ℕ) :
    bwdRaw (fwdRaw cfg p) = (cfg, p) := by
  rcases cfg with ⟨idx, s1, s2, s3⟩
  rcases p with ⟨u, v, w⟩
  set X := signedOdd s1 u
  set Y := signedOdd s2 v
  set Z := signedOdd s3 w
  have hX : X % 2 = 1 := signedOdd_mod_two s1 u
  have hY : Y % 2 = 1 := signedOdd_mod_two s2 v
  have hZ : Z % 2 = 1 := signedOdd_mod_two s3 w
  have hYZ_even : (Y + Z) % 2 ≠ 1 := by omega
  have hYZ_sub_even : (Y - Z) % 2 ≠ 1 := by omega
  have hdiv1 : ((Y + Z) + (Y - Z)) / 2 = Y := by omega
  have hdiv2 : ((Y + Z) - (Y - Z)) / 2 = Z := by omega
  fin_cases idx
  · change bwdRaw (X, Y + Z, Y - Z) = ((0, s1, s2, s3), (u, v, w))
    unfold bwdRaw
    dsimp only
    rw [if_pos hX]
    dsimp only
    rw [hdiv1, hdiv2]
    simp only [X, Y, Z, signOf_signedOdd, idxOf_signedOdd]
  · change bwdRaw (Y + Z, X, Y - Z) = ((1, s1, s2, s3), (u, v, w))
    unfold bwdRaw
    dsimp only
    rw [if_neg hYZ_even, if_pos hX]
    dsimp only
    rw [hdiv1, hdiv2]
    simp only [X, Y, Z, signOf_signedOdd, idxOf_signedOdd]
  · change bwdRaw (Y + Z, Y - Z, X) = ((2, s1, s2, s3), (u, v, w))
    unfold bwdRaw
    dsimp only
    rw [if_neg hYZ_even, if_neg hYZ_sub_even]
    dsimp only
    rw [hdiv1, hdiv2]
    simp only [X, Y, Z, signOf_signedOdd, idxOf_signedOdd]

private lemma fwdRaw_bwdRaw {p : ℤ × ℤ × ℤ} (hp : sodaliteVertex p) :
    fwdRaw (bwdRaw p).1 (bwdRaw p).2 = p := by
  rcases p with ⟨x, y, z⟩
  rw [sodaliteVertex_iff] at hp
  simp only [fwdRaw, bwdRaw]
  by_cases hx : x % 2 = 1
  · have hyz : evenPairMod4 y z := by
      rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · unfold evenPairMod4 at h; omega
      · unfold evenPairMod4 at h; omega
    have hY_odd : ((y + z) / 2) % 2 = 1 := by unfold evenPairMod4 at hyz; omega
    have hZ_odd : ((y - z) / 2) % 2 = 1 := by unfold evenPairMod4 at hyz; omega
    simp only [hx, ↓reduceIte, place, signedOdd_signOf_idxOf hx,
      signedOdd_signOf_idxOf hY_odd, signedOdd_signOf_idxOf hZ_odd, Prod.mk.injEq]
    unfold evenPairMod4 at hyz
    exact ⟨trivial, by omega, by omega⟩
  · by_cases hy : y % 2 = 1
    · have hxz : evenPairMod4 x z := by
        rcases hp with ⟨h1, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h1 hx
        · exact h
        · unfold evenPairMod4 at h; omega
      have hY_odd : ((x + z) / 2) % 2 = 1 := by unfold evenPairMod4 at hxz; omega
      have hZ_odd : ((x - z) / 2) % 2 = 1 := by unfold evenPairMod4 at hxz; omega
      simp only [hx, hy, ↓reduceIte, place, signedOdd_signOf_idxOf hy,
        signedOdd_signOf_idxOf hY_odd, signedOdd_signOf_idxOf hZ_odd, Prod.mk.injEq]
      unfold evenPairMod4 at hxz
      exact ⟨by omega, trivial, by omega⟩
    · have hzx : z % 2 = 1 ∧ evenPairMod4 x y := by
        rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ | h
        · exact absurd h1 hx
        · exact absurd h1 hy
        · exact h
      have hY_odd : ((x + y) / 2) % 2 = 1 := by unfold evenPairMod4 at hzx; omega
      have hZ_odd : ((x - y) / 2) % 2 = 1 := by unfold evenPairMod4 at hzx; omega
      simp only [hx, hy, ↓reduceIte, place, signedOdd_signOf_idxOf hzx.1,
        signedOdd_signOf_idxOf hY_odd, signedOdd_signOf_idxOf hZ_odd, Prod.mk.injEq]
      unfold evenPairMod4 at hzx
      exact ⟨by omega, by omega, trivial⟩

private def sodEquiv (n : ℕ) :
    (Fin 3 × Bool × Bool × Bool) × ↑(triSet n) ≃ ↑(sodSet (8 * n + 5)) where
  toFun := fun ⟨cfg, ⟨p, hp⟩⟩ => ⟨fwdRaw cfg p, fwdRaw_mem cfg hp⟩
  invFun := fun ⟨p, hp⟩ => ⟨(bwdRaw p).1, ⟨(bwdRaw p).2, bwdRaw_mem hp⟩⟩
  left_inv := by
    rintro ⟨cfg, ⟨p, hp⟩⟩
    dsimp only
    have h := bwdRaw_fwdRaw cfg p
    have h1 : (bwdRaw (fwdRaw cfg p)).1 = cfg := congrArg Prod.fst h
    have h2 : (bwdRaw (fwdRaw cfg p)).2 = p := congrArg Prod.snd h
    exact Prod.ext h1 (Subtype.ext h2)
  right_inv := by
    rintro ⟨p, hp⟩
    exact Subtype.ext (fwdRaw_bwdRaw hp.1)

private lemma thetaCoefficient_eight_mul_add_five (n : ℕ) :
    thetaCoefficient (8 * n + 5) = 24 * a n := by
  change (sodSet (8 * n + 5)).ncard = 24 * (triSet n).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr (sodEquiv n), Nat.card_prod]
  have hcard : Nat.card (Fin 3 × Bool × Bool × Bool) = 24 := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard]

private theorem main_proof : ∀ k : ℕ, thetaCoefficient k =
    if k % 8 = 5 then 24 * a ((k - 5) / 8) else 0 := by
  intro k
  split_ifs with hk
  · have hkeq : k = 8 * ((k - 5) / 8) + 5 := by omega
    conv_lhs => rw [hkeq]
    exact thetaCoefficient_eight_mul_add_five ((k - 5) / 8)
  · exact thetaCoefficient_eq_zero_of_mod_ne hk

end OMA.S_oeis_a045831

theorem OMA.solution : type_of% @OMA.S_oeis_a045831.main :=
  OMA.S_oeis_a045831.main_proof
