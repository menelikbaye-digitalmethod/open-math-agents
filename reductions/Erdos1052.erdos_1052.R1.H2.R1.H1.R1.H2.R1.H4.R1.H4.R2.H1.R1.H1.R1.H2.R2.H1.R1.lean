import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2
import Mathlib

/-! Exclude the entire branches at 11 and 19 by the parent search with the supplier-of-13 restriction. At 17, the exact 2-adic levels 3 through 7 are impossible, and the prime 283 cannot divide the half exponent. The Proth argument for the latter adapts OMA.ProthAudit from the A078680 reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2_H1_R1
open Finset
open scoped BigOperators Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem no11 {m K K' : ℕ} {P : Finset ℕ}
    (C : ((11 : ℕ).Prime ∧ 5 ≤ (11 : ℕ) ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ ((((11 : ℕ) : ℕ) : ℚ) ^ 8 + 1) / (((11 : ℕ) : ℕ) : ℚ) ^ 8 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (11 : ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (11 : ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (11 : ℕ) → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ 64 ≤ m)) (zero : 0 ∉ P)
    (hSt : (∀ x ∈ ([3, 5, 7, 13] : List ℕ), x ∈ P) ∧ ([3, 5, 7, 13] : List ℕ).Nodup ∧
      (∀ y ∈ ([11, 103, 571, 1663, 2287, 3301] : List ℕ), y ∉ P) ∧ ∀ p ∈ P, p < 3 → p ∈ ([3, 5, 7, 13] : List ℕ)) : False :=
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
    C [0] (fun h => zero (h 0 (by simp))) 80 [3, 5, 7, 13] [11, 103, 571, 1663, 2287, 3301] 3 (by decide) (by decide +kernel) hSt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem no19 {m K K' : ℕ} {P : Finset ℕ}
    (C : ((19 : ℕ).Prime ∧ 5 ≤ (19 : ℕ) ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ ((((19 : ℕ) : ℕ) : ℚ) ^ 8 + 1) / (((19 : ℕ) : ℕ) : ℚ) ^ 8 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (19 : ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (19 : ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (19 : ℕ) → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ 64 ≤ m)) (zero : 0 ∉ P)
    (hSt : (∀ x ∈ ([3, 5, 7, 13] : List ℕ), x ∈ P) ∧ ([3, 5, 7, 13] : List ℕ).Nodup ∧
      (∀ y ∈ ([19, 103, 1663, 3301] : List ℕ), y ∉ P) ∧ ∀ p ∈ P, p < 3 → p ∈ ([3, 5, 7, 13] : List ℕ)) : False :=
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
    C [0] (fun h => zero (h 0 (by simp))) 80 [3, 5, 7, 13] [19, 103, 1663, 3301] 3 (by decide) (by decide +kernel) hSt

private theorem prime_of_certificate (d e a : ℕ)
    (hd : 0 < d) (hbound : d < 2 ^ (e + 1))
    (hcert : (d * 2 ^ (e + 1) + 1) ∣ (a ^ (d * 2 ^ e) + 1)) :
    Nat.Prime (d * 2 ^ (e + 1) + 1) := by
  let N := d * 2 ^ (e + 1) + 1
  let p := N.minFac
  have ht : 0 < (2 : ℕ) ^ (e + 1) := by positivity
  have hN : 1 < N := Nat.lt_add_one_iff.mpr (Nat.succ_le_of_lt (Nat.mul_pos hd ht))
  have hp : Nat.Prime p := Nat.minFac_prime (ne_of_gt hN)
  have hpd : p ∣ N := Nat.minFac_dvd N
  have hp2 : 2 < p := by
    refine lt_of_le_of_ne hp.two_le ?_
    intro he
    have htwo : 2 ∣ N := he.symm ▸ hpd
    obtain ⟨c, hc⟩ := htwo
    dsimp [N] at hc
    rw [pow_succ, ← mul_assoc] at hc
    omega
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  let b := (a : ZMod p) ^ d
  have hplus : ((a ^ (d * 2 ^ e) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hpd.trans hcert)
  have hpow : b ^ (2 ^ e) = -1 := by
    push_cast at hplus
    rw [pow_mul] at hplus
    exact eq_neg_of_add_eq_zero_left hplus
  have hne : b ^ (2 ^ e) ≠ 1 := hpow ▸ ZMod.neg_one_ne_one
  have hb : b ≠ 0 := by
    intro hb
    exact (neg_ne_zero.mpr one_ne_zero) (hpow.symm.trans (by simp [hb]))
  have hnext : b ^ (2 ^ (e + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hord : orderOf b = 2 ^ (e + 1) := by
    obtain ⟨k, hk, heq⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hnext)
    have hnk : ¬ k ≤ e := by
      intro hle
      have hdiv : orderOf b ∣ 2 ^ e := heq ▸ pow_dvd_pow 2 hle
      exact hne (orderOf_dvd_iff_pow_eq_one.mp hdiv)
    have hke : k = e + 1 := by omega
    simpa only [hke] using heq
  have hlarge : 2 ^ (e + 1) ≤ p - 1 :=
    Nat.le_of_dvd (by omega) (hord ▸ ZMod.orderOf_dvd_card_sub_one hb)
  by_contra hnot
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  dsimp [N] at hsq
  have hpp : 2 ^ (e + 1) + 1 ≤ p := by omega
  have hmul : d * 2 ^ (e + 1) < (2 : ℕ) ^ (e + 1) * 2 ^ (e + 1) :=
    Nat.mul_lt_mul_of_pos_right hbound ht
  nlinarith [Nat.mul_self_le_mul_self hpp]

private theorem prime_of_mod_certificate (d e a : ℕ)
    (hd : 0 < d) (hbound : d < 2 ^ (e + 1))
    (hcert : (a ^ (d * 2 ^ e)) % (d * 2 ^ (e + 1) + 1) = d * 2 ^ (e + 1)) :
    Nat.Prime (d * 2 ^ (e + 1) + 1) := by
  apply prime_of_certificate d e a hd hbound
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hcert]
  have hmod : 1 % (d * 2 ^ (e + 1) + 1) = 1 :=
    Nat.mod_eq_of_lt (Nat.lt_add_one_iff.mpr (Nat.succ_le_of_lt (by positivity)))
  rw [hmod, Nat.mod_self]

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v f b (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem next_divisor {d e : ℕ} (pos : 0<d) (hd : d∣e) (h : e%(2*d)≠d) : 2*d∣e := by
  obtain ⟨u,hu⟩ := hd
  rcases Nat.even_or_odd u with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨k,by rw [hu,hk]; ring⟩
  · exfalso
    apply h
    rw [show e=d+(2*d)*k by rw [hu,hk]; ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

private theorem component_dvd {n x q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (xin : x∣n) (hq : q.Prime) (hn2 : ¬q∣2)
    (hd : q∣1+x^n.factorization x) : q∣n := by
  have xm := Nat.mem_primeFactors.mpr ⟨hx,xin,hn.2.ne'⟩
  have D := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) xm)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at D
  exact (hq.dvd_mul.mp D).resolve_left hn2

private theorem large_a {a u : ℕ} (hu : 1<u) (eq : a=2*u)
    (res : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p%8=1 ∨ p%8=3)) : 64≤a := by
  have p := Nat.minFac_prime (by omega : u≠1)
  have lo := (res _ p (Nat.minFac_dvd u)).1
  have le := Nat.le_of_dvd (by omega : 0<u) (Nat.minFac_dvd u)
  omega

private theorem residue283 {a u : ℕ} (eq : a=2*u) (h4 : a%4=2) (hd : 283∣u) :
    a % (2*566) = 566 := by
  obtain ⟨k,hk⟩ := hd
  omega

set_option maxRecDepth 8192 in
private theorem qr_prime : Nat.Prime 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 := by
  have sub : (5 ^ 7770675568902916283677847627294075626569630143801707901335142330920401221866022240256) % 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 = 15541351137805832567355695254588151253139260287603415802670284661840802443732044480512 := by
    rw [← powMod_eq 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 71 5 7770675568902916283677847627294075626569630143801707901335142330920401221866022240256 (by decide +kernel)]
    decide +kernel
  have modulus : 2787593149816327892691964784081045188247553 * 2^(141+1) + 1 = 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 := by decide +kernel
  have exponent : 2787593149816327892691964784081045188247553 * 2^141 = 7770675568902916283677847627294075626569630143801707901335142330920401221866022240256 := by decide +kernel
  have value : 2787593149816327892691964784081045188247553 * 2^(141+1) = 15541351137805832567355695254588151253139260287603415802670284661840802443732044480512 := by decide +kernel
  have cert : 5^(2787593149816327892691964784081045188247553 * 2^141) % (2787593149816327892691964784081045188247553*2^(141+1)+1) = 2787593149816327892691964784081045188247553*2^(141+1) := calc
    _ = 5^7770675568902916283677847627294075626569630143801707901335142330920401221866022240256 % 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 := congrArg₂ (fun b c : ℕ => 5^b % c) exponent modulus
    _ = 15541351137805832567355695254588151253139260287603415802670284661840802443732044480512 := sub
    _ = _ := value.symm
  exact modulus ▸ prime_of_mod_certificate 2787593149816327892691964784081045188247553 141 5 (by decide) (by decide) cert

private theorem ban283 {n u : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (eq : padicValNat 2 n=2*u) (h4 : padicValNat 2 n%4=2)
    (hP : ∀ p, p∈P ↔ p.Prime ∧ p∣n ∧ p≠2 ∧ p≠17)
    (closed : ∀ c : ℕ, c.Prime → c≠2 → c≠17 → ∀ p∈P, c∣p+1 → c∈P)
    (five : ∀ p∈P, ¬5∣p+1) : ¬283∣u := by
  intro hd
  have r := residue283 eq h4 hd
  have seed : 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 ∣ 1+2^padicValNat 2 n :=
    (by decide +kernel : 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 ∣ 1+2^(566:ℕ)).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul r)
  rw [← Nat.factorization_def n Nat.prime_two] at seed
  have qd := component_dvd hn Nat.prime_two
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
    qr_prime (by decide) seed
  have qmem := (hP 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513).mpr ⟨qr_prime,qd,by decide,by decide⟩
  have h73 := closed 73 (by decide) (by decide) (by decide) 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 qmem (by decide +kernel)
  have h37 := closed 37 (by decide) (by decide) (by decide) 73 h73 (by decide)
  have h19 := closed 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  exact five 19 h19 (by decide)

set_option maxRecDepth 8192 in
private theorem limits17 {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zmem : 17∣n) (hP : ∀ p, p∈P ↔ p.Prime ∧ p∣n ∧ p≠2 ∧ p≠17)
    (h5 : 5∈P) (h8 : n.factorization 17%8=0)
    (unique : ∀ c : ℕ, c.Prime → c≠2 → c≠17 → ∀ p∈P, ∀ q∈P, c∣p+1 → c∣q+1 → p=q)
    (sq : ∀ c : ℕ, c.Prime → c≠2 → c≠17 → ∀ p∈P, ¬c*c∣p+1)
    (five : ∀ p∈P, ¬5∣p+1) : 256∣n.factorization 17 := by
  let e := n.factorization 17
  have get {q d : ℕ} (hp : q.Prime) (n2 : ¬q∣2) (n17 : q≠17)
      (seed : q∣1+17^d) (hh : e%(2*d)=d) : q∈P := by
    have mul := seed.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul hh)
    have mem := component_dvd hn (by decide : Nat.Prime 17) zmem hp n2 mul
    exact (hP q).mpr ⟨hp,mem,fun eq => n2 (by rw [eq]),n17⟩
  have no3 (p : ℕ) (pm : p∈P) (ne : p≠5) (d : 3∣p+1) : False :=
    ne (unique 3 (by decide) (by decide) (by decide) p pm 5 h5 d (by decide))
  have f3 (h : e%16=8) : False :=
    sq 7 (by decide) (by decide) (by decide) 18913
      (get (by norm_num) (by decide) (by decide) (by decide +kernel : 18913∣1+17^8) h) (by decide)
  have f4 (h : e%32=16) : False :=
    no3 257 (get (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide +kernel : 257∣1+17^16) h)
      (by decide) (by decide)
  have f5 (h : e%64=32) : False :=
    no3 1409 (get (by norm_num) (by decide) (by decide) (by decide +kernel : 1409∣1+17^32) h)
      (by decide) (by decide)
  have f6 (h : e%128=64) : False :=
    five 769 (get (by norm_num) (by decide) (by decide) (by decide +kernel : 769∣1+17^64) h) (by decide)
  have f7 (h : e%256=128) : False :=
    no3 3329 (get (by norm_num) (by decide) (by decide) (by decide +kernel : 3329∣1+17^128) h)
      (by decide) (by decide)
  have d8 : 8∣e := Nat.dvd_of_mod_eq_zero h8
  exact next_divisor (by decide) (next_divisor (by decide) (next_divisor (by decide)
    (next_divisor (by decide) (next_divisor (by decide) d8 f3) f4) f5) f6) f7

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (17 ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  17^(n.factorization 17) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase 17, (p+1)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 17 ∧ 4549 ≤ p ∧ 13 ∣ p+1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p) →
    256 ∣ n.factorization 17 → ¬ 283 ∣ u → u.Prime → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (17 ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  17^(n.factorization 17) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase 17, (p+1)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 17 ∧ 4549 ≤ p ∧ 13 ∣ p+1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p) →
    256 ∣ n.factorization 17 → ¬ 283 ∣ u → (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p < u) → padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨A,pa⟩ ⟨B,pb⟩
  refine ⟨max A B, ?_⟩
  intro n hn z zs uniq e8 h4 h20 h28 d3 d5 d7 d13 u ugt eq info special supplier lower
  simp only [Finset.mem_insert, Finset.mem_singleton] at zs
  have hz := ((uniq z).mpr rfl).1
  have big := large_a ugt eq info
  have z7 : 7 ≤ z := by omega
  obtain ⟨P,m,K,K',C,_,mem⟩ := OMA.ZW8S.setup2 hn hz z7 uniq e8 h4 big
  have zero : 0 ∉ P := fun h => Nat.not_prime_zero ((mem 0).mp h).1
  have zabs : z ∉ P := fun h => ((mem z).mp h).2.2.2 rfl
  have coremem : ∀ x ∈ ([3,5,7,13] : List ℕ), x ∈ P := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (mem _).mpr ⟨by decide,d3,by decide,by omega⟩
    · exact (mem _).mpr ⟨by decide,d5,by decide,by omega⟩
    · exact (mem _).mpr ⟨by decide,d7,by decide,by omega⟩
    · exact (mem _).mpr ⟨by decide,d13,by decide,by omega⟩
  have small : ∀ p ∈ P, p < 3 → p ∈ ([3,5,7,13] : List ℕ) := by
    intro p hp lt
    obtain ⟨prime,_,ne,_⟩ := (mem p).mp hp
    have two := prime.two_le
    omega
  have bad (p : ℕ) (lo : 103 ≤ p) (hi : p < 4549) (div : 13 ∣ p+1) : p ∉ P := by
    intro hp
    obtain ⟨prime,hd,_,ne⟩ := (mem p).mp hp
    exact hi.not_ge (lower p prime hd ne lo div)
  rcases zs with rfl | rfl | rfl
  · exfalso
    apply no11 C zero
    refine ⟨coremem,by decide,?_,small⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zabs
    all_goals exact bad _ (by decide) (by decide) (by decide)
  · obtain ⟨_,_,_,_,_,_,_,closed,unique,sq,five,_⟩ := C
    have zd := (dvd_pow_self 17 (by decide : (2:ℕ) ≠ 0)).trans (((uniq 17).mpr rfl).2.2)
    have e256 := limits17 hn zd mem (coremem 5 (by simp)) e8 unique sq five
    have no283 := ban283 hn eq h4 mem closed five
    by_cases prime : u.Prime
    · exact (pa n hn uniq e8 h4 h20 h28 d3 d5 d7 d13 u ugt eq info special supplier lower e256 no283 prime).trans
        (le_max_left A B)
    · have minprime := Nat.minFac_prime (by omega : u ≠ 1)
      have less : u.minFac < u := by
        have le := Nat.le_of_dvd (by omega : 0<u) (Nat.minFac_dvd u)
        exact lt_of_le_of_ne le (fun equal => prime (equal ▸ minprime))
      exact (pb n hn uniq e8 h4 h20 h28 d3 d5 d7 d13 u ugt eq info special supplier lower e256 no283
        ⟨_,minprime,Nat.minFac_dvd u,less⟩).trans (le_max_right A B)
  · exfalso
    apply no19 C zero
    refine ⟨coremem,by decide,?_,small⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact zabs
    all_goals exact bad _ (by decide) (by decide) (by decide)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2_H1_R1
