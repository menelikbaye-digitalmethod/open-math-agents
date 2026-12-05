import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @galkatz373

/-!
# 23-core forced next prime: at least one of 16381, 16921, 16927 divides n (for a ≥ 64)

In the fixed 23-core `X = [3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461]` with `8 ∣ v_23(n)` and `a = v_2(n) ≥ 64`,
the abundancy gap `2 / ∏ (p+1)/p - 1` is `≈ 6.695 × 10⁻⁵`, so no simple odd prime outside `X` can lie below `14937`.
Running the certified `OMA.ZW8S` frontier search from `X` with `Y = [23, 16381, 16921, 16927]` closes the entire
complement (`¬ 16381 ∣ n ∧ ¬ 16921 ∣ n ∧ ¬ 16927 ∣ n`) in 344 nodes (max depth 31) via `decide +kernel`.
Each of the three remaining cases `H1` (`16381 ∣ n`), `H2` (`16921 ∣ n`), `H3` (`16927 ∣ n`) cuts the remaining
abundancy gap by roughly an order of magnitude (forcing every further simple prime above `169429`, `127400`, `127000`
respectively).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R3

set_option maxHeartbeats 0 in
private theorem close_complement {m K K' : ℕ} {P : Finset ℕ}
    (C : ((23 : ℕ).Prime ∧ 5 ≤ 23 ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ (((23 : ℕ) : ℚ) ^ 8 + 1) / ((23 : ℕ) : ℚ) ^ 8 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 23 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 23 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 23 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ 64 ≤ m))
    (hP0 : 0 ∉ P)
    (hSt : ((∀ x₁ ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ), x₁ ∈ P) ∧
      ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ).Nodup ∧
      (∀ y₁ ∈ ([23, 16381, 16921, 16927] : List ℕ), y₁ ∉ P) ∧
      ∀ p₁ ∈ P, p₁ < 3 → p₁ ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ))) : False :=
  OMA.ZW8S.chunk_sound
    (subProdsLe := ⟨fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l,
      fun _ => rfl, fun _ _ _ => rfl⟩)
    (powMod := ⟨fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (comp := ⟨fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v))),
      fun _ => rfl⟩)
    (opens := ⟨fun X => X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0)),
      fun _ => rfl⟩)
    (opensCons := ⟨fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0),
      fun _ _ _ => rfl⟩)
    (succProd := ⟨fun X => (X.map (fun x => x + 1)).prod,
      fun _ => rfl⟩)
    (candsA := ⟨fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N)),
      fun _ _ _ => rfl⟩)
    (cands := ⟨fun z X N => (fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun X => X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))) X) N,
      fun _ _ _ => rfl⟩)
    (memB := ⟨fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l,
      fun _ => rfl, fun _ _ _ => rfl⟩)
    (dead := ⟨fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y,
      fun _ _ _ => rfl⟩)
    (minOpt := ⟨fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
      | none => some v
      | some u => some (min v u)) l,
      rfl, fun _ _ => rfl⟩)
    (firstLive := ⟨fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
      | none => some v
      | some u => some (min v u)) l) l with
      | none => none
      | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (upOkA := ⟨fun Pi S => Nat.ble (2 * Pi) S,
      fun _ _ => rfl⟩)
    (jOf := ⟨fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length,
      fun _ _ => rfl⟩)
    (lowOkA := ⟨fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 8 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 8 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3)),
      fun _ _ _ _ _ => rfl⟩)
    (search := ⟨fun z core k => Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih X Y N O S Pi l => (fun Pi S => Nat.ble (2 * Pi) S) Pi S || (fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 8 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 8 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3))) z O S Pi N || core.all (fun c => (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) c X) ||
      match (fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
      | none => some v
      | some u => some (min v u)) l) l with
      | none => none
      | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k) X Y (l.length + 1) l with
      | none => ih X Y (2 * N - 1) O S Pi ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z O (2 * N - 1))
      | some (y, r) => ih (y :: X) Y y ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) ((y + 1) * S) (y * Pi) ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) y) && ih X (y :: Y) N O S Pi r) k,
      fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩)
    C [0] (fun hc => hP0 (hc 0 (by simp))) 60
    [3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461]
    [23, 16381, 16921, 16927] 3 (by norm_num) (by decide +kernel) hSt

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({23} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    16381 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({23} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    16921 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({23} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    16927 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3
  refine ⟨max (max A1 A2) (max A3 63), fun n hn z hz hS he ha4 ha20 ha28 h3n h5n h7n h13 h2src hcore => ?_⟩
  by_cases h16381 : 16381 ∣ n
  · exact (hA1 n hn z hz hS he ha4 ha20 ha28 h3n h5n h7n h13 h2src hcore h16381).trans
      (le_trans (le_max_left _ _) (le_max_left _ _))
  by_cases h16921 : 16921 ∣ n
  · exact (hA2 n hn z hz hS he ha4 ha20 ha28 h3n h5n h7n h13 h2src hcore h16921).trans
      (le_trans (le_max_right _ _) (le_max_left _ _))
  by_cases h16927 : 16927 ∣ n
  · exact (hA3 n hn z hz hS he ha4 ha20 ha28 h3n h5n h7n h13 h2src hcore h16927).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  by_cases hm : 64 ≤ padicValNat 2 n
  · have hz23 : z = 23 := Finset.mem_singleton.mp hz
    subst hz23
    obtain ⟨P, m, K, K', C, hSt0, hPn⟩ :=
      OMA.ZW8S.setup2 hn (by norm_num) (by norm_num) hS he ha4 hm
    have hP0 : 0 ∉ P := fun h0 => Nat.not_prime_zero ((hPn 0).mp h0).1
    have hSt : ((∀ x₁ ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ), x₁ ∈ P) ∧
        ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ).Nodup ∧
        (∀ y₁ ∈ ([23, 16381, 16921, 16927] : List ℕ), y₁ ∉ P) ∧
        ∀ p₁ ∈ P, p₁ < 3 → p₁ ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ)) := by
      refine ⟨?_, by decide, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hSt0.1 3 (by simp)
        · exact hSt0.1 5 (by simp)
        · exact (hPn 7).mpr ⟨by norm_num, hcore 7 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 13).mpr ⟨by norm_num, hcore 13 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 103).mpr ⟨by norm_num, hcore 103 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 367).mpr ⟨by norm_num, hcore 367 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 733).mpr ⟨by norm_num, hcore 733 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 823).mpr ⟨by norm_num, hcore 823 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 4231).mpr ⟨by norm_num, hcore 4231 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 8191).mpr ⟨by norm_num, hcore 8191 (by simp), by norm_num, by norm_num⟩
        · exact (hPn 8461).mpr ⟨by norm_num, hcore 8461 (by simp), by norm_num, by norm_num⟩
      · intro y hy hyP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hSt0.2.2.1 23 (by simp) hyP
        · exact h16381 ((hPn 16381).mp hyP).2.1
        · exact h16921 ((hPn 16921).mp hyP).2.1
        · exact h16927 ((hPn 16927).mp hyP).2.1
      · intro p hp hp3
        have h35 := hSt0.2.2.2 p hp hp3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h35 ⊢
        rcases h35 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    exact False.elim (close_complement C hP0 hSt)
  · exact le_trans (by omega : padicValNat 2 n ≤ 63)
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R3
