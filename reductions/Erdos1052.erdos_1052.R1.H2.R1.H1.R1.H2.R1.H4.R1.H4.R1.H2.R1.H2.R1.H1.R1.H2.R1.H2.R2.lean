import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# The 13 suppliers in the 41 branch

If the binary exponent is at least 64 and the five prescribed simple primes occur,
the unitary balance forces 1663, 2131, or 3301. Each supplies 13 in its successor.
Only one can occur, and the binary exponent cannot also supply 13.

The finite certificate uses @Kay0k1's merged `OMA.ZR12S.chunk_sound` (#57229),
which builds on @aroth01's search and @adammcarter's product formula. Only the
initial state and its three excluded primes are changed in the search.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Extending the list of included or excluded primes preserves its membership proof. -/
private theorem extend_members {l : List ℕ} {p : ℕ} {A : ℕ → Prop}
    (h : ∀ q ∈ l, A q) (hp : A p) : ∀ q ∈ (l ++ [p]), A q := by
  intro q hq
  rcases List.mem_append.mp hq with hl | hr
  · exact h q hl
  · exact (List.mem_singleton.mp hr) ▸ hp

section Certificate

-- This is the evaluator underlying ZR12S.chunk_sound, with z=41 and N=3.
-- The excluded primes are tested in independent cells to bound kernel memory use.
variable (replay : {f : ℕ → List ℕ → List ℕ → Bool // ∀ fuel X Y, f fuel X Y = ((show ℕ → List ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool from fun z core k => Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih X Y N O S Pi l => (fun Pi S => Nat.ble (2 * Pi) S) Pi S || (fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3))) z O S Pi N || core.all (fun c => (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) c X) ||
          match (fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
          | none => some v
          | some u => some (min v u)) l) l with
          | none => none
          | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k) X Y (l.length + 1) l with
          | none => ih X Y (2 * N - 1) O S Pi ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z O (2 * N - 1))
          | some (y, r) => ih (y :: X) Y y ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) ((y + 1) * S) (y * Pi) ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) y) && ih X (y :: Y) N O S Pi r) k) 41 [0] fuel X Y 3 ((show List ℕ → List ℕ from fun X => X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))) X) ((show List ℕ → ℕ from fun X => (X.map (fun x => x + 1)).prod) X) X.prod ((show ℕ → List ℕ → ℕ → List ℕ from fun z X N => (fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun X => X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))) X) N) 41 X 3))})

set_option maxRecDepth 16000 in
private theorem certificate_1 : replay.1 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191, 17053, 8527] [41, 1663, 2131, 3301] = true :=
  (replay.2 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191, 17053, 8527] [41, 1663, 2131, 3301]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_2 : replay.1 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191, 17053] [41, 1663, 2131, 3301, 8527] = true :=
  (replay.2 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191, 17053] [41, 1663, 2131, 3301, 8527]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_3 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191] [41, 1663, 2131, 3301, 17053] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191] [41, 1663, 2131, 3301, 17053]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_4 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381] [41, 1663, 2131, 3301, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381] [41, 1663, 2131, 3301, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_5 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 8191] [41, 1663, 2131, 3301, 16381] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 8191] [41, 1663, 2131, 3301, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_6 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071] [41, 1663, 2131, 3301, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071] [41, 1663, 2131, 3301, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_7 : replay.1 30 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381, 8191, 17053] [41, 1663, 2131, 3301, 131071] = true :=
  (replay.2 30 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381, 8191, 17053] [41, 1663, 2131, 3301, 131071]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_8 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381, 8191] [41, 1663, 2131, 3301, 131071, 17053] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381, 8191] [41, 1663, 2131, 3301, 131071, 17053]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_9 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381] [41, 1663, 2131, 3301, 131071, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381] [41, 1663, 2131, 3301, 131071, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_10 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 8191] [41, 1663, 2131, 3301, 131071, 16381] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 8191] [41, 1663, 2131, 3301, 131071, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_11 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983] [41, 1663, 2131, 3301, 131071, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983] [41, 1663, 2131, 3301, 131071, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_12 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381, 8191, 8527] [41, 1663, 2131, 3301, 41983] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381, 8191, 8527] [41, 1663, 2131, 3301, 41983]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_13 : replay.1 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381, 8191] [41, 1663, 2131, 3301, 41983, 8527] = true :=
  (replay.2 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381, 8191] [41, 1663, 2131, 3301, 41983, 8527]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_14 : replay.1 26 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381] [41, 1663, 2131, 3301, 41983, 8191] = true :=
  (replay.2 26 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381] [41, 1663, 2131, 3301, 41983, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_15 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 8191] [41, 1663, 2131, 3301, 41983, 16381] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 8191] [41, 1663, 2131, 3301, 41983, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_16 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783] [41, 1663, 2131, 3301, 41983, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783] [41, 1663, 2131, 3301, 41983, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_17 : replay.1 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527, 17053, 16381] [41, 1663, 2131, 3301, 166783] = true :=
  (replay.2 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527, 17053, 16381] [41, 1663, 2131, 3301, 166783]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_18 : replay.1 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527, 17053] [41, 1663, 2131, 3301, 166783, 16381] = true :=
  (replay.2 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527, 17053] [41, 1663, 2131, 3301, 166783, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_19 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527] [41, 1663, 2131, 3301, 166783, 17053] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527] [41, 1663, 2131, 3301, 166783, 17053]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_20 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071] [41, 1663, 2131, 3301, 166783, 8527] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071] [41, 1663, 2131, 3301, 166783, 8527]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_21 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381, 8191, 8527] [41, 1663, 2131, 3301, 166783, 131071] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381, 8191, 8527] [41, 1663, 2131, 3301, 166783, 131071]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_22 : replay.1 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381, 8191] [41, 1663, 2131, 3301, 166783, 131071, 8527] = true :=
  (replay.2 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381, 8191] [41, 1663, 2131, 3301, 166783, 131071, 8527]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_23 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381] [41, 1663, 2131, 3301, 166783, 131071, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381] [41, 1663, 2131, 3301, 166783, 131071, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_24 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 8191] [41, 1663, 2131, 3301, 166783, 131071, 16381] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 8191] [41, 1663, 2131, 3301, 166783, 131071, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_25 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983] [41, 1663, 2131, 3301, 166783, 131071, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983] [41, 1663, 2131, 3301, 166783, 131071, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_26 : replay.1 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 16381, 8191] [41, 1663, 2131, 3301, 166783, 41983] = true :=
  (replay.2 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 16381, 8191] [41, 1663, 2131, 3301, 166783, 41983]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_27 : replay.1 26 [3, 5, 7, 13, 127, 163, 1303, 83311, 16381] [41, 1663, 2131, 3301, 166783, 41983, 8191] = true :=
  (replay.2 26 [3, 5, 7, 13, 127, 163, 1303, 83311, 16381] [41, 1663, 2131, 3301, 166783, 41983, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_28 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 8191] [41, 1663, 2131, 3301, 166783, 41983, 16381] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 8191] [41, 1663, 2131, 3301, 166783, 41983, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_29 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 83311] [41, 1663, 2131, 3301, 166783, 41983, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 83311] [41, 1663, 2131, 3301, 166783, 41983, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_30 : replay.1 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 426973, 17053] [41, 1663, 2131, 3301, 83311] = true :=
  (replay.2 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 426973, 17053] [41, 1663, 2131, 3301, 83311]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_31 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 426973] [41, 1663, 2131, 3301, 83311, 17053] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 426973] [41, 1663, 2131, 3301, 83311, 17053]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_32 : replay.1 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 17053, 8527] [41, 1663, 2131, 3301, 83311, 426973] = true :=
  (replay.2 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 17053, 8527] [41, 1663, 2131, 3301, 83311, 426973]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_33 : replay.1 25 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 17053] [41, 1663, 2131, 3301, 83311, 426973, 8527] = true :=
  (replay.2 25 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 17053] [41, 1663, 2131, 3301, 83311, 426973, 8527]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_34 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191] [41, 1663, 2131, 3301, 83311, 426973, 17053] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191] [41, 1663, 2131, 3301, 83311, 426973, 17053]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_35 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381] [41, 1663, 2131, 3301, 83311, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381] [41, 1663, 2131, 3301, 83311, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_36 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 8191] [41, 1663, 2131, 3301, 83311, 16381] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 8191] [41, 1663, 2131, 3301, 83311, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_37 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071] [41, 1663, 2131, 3301, 83311, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071] [41, 1663, 2131, 3301, 83311, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_38 : replay.1 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191, 426973] [41, 1663, 2131, 3301, 83311, 131071] = true :=
  (replay.2 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191, 426973] [41, 1663, 2131, 3301, 83311, 131071]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_39 : replay.1 29 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191, 8527] [41, 1663, 2131, 3301, 83311, 131071, 426973] = true :=
  (replay.2 29 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191, 8527] [41, 1663, 2131, 3301, 83311, 131071, 426973]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_40 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191] [41, 1663, 2131, 3301, 83311, 131071, 426973, 8527] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191] [41, 1663, 2131, 3301, 83311, 131071, 426973, 8527]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_41 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381] [41, 1663, 2131, 3301, 83311, 131071, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381] [41, 1663, 2131, 3301, 83311, 131071, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_42 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 8191] [41, 1663, 2131, 3301, 83311, 131071, 16381] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 8191] [41, 1663, 2131, 3301, 83311, 131071, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_43 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983] [41, 1663, 2131, 3301, 83311, 131071, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983] [41, 1663, 2131, 3301, 83311, 131071, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_44 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 16381, 8191] [41, 1663, 2131, 3301, 83311, 41983] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 16381, 8191] [41, 1663, 2131, 3301, 83311, 41983]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_45 : replay.1 26 [3, 5, 7, 13, 127, 163, 1303, 166783, 16381] [41, 1663, 2131, 3301, 83311, 41983, 8191] = true :=
  (replay.2 26 [3, 5, 7, 13, 127, 163, 1303, 166783, 16381] [41, 1663, 2131, 3301, 83311, 41983, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_46 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 8191] [41, 1663, 2131, 3301, 83311, 41983, 16381] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 8191] [41, 1663, 2131, 3301, 83311, 41983, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_47 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 166783] [41, 1663, 2131, 3301, 83311, 41983, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 166783] [41, 1663, 2131, 3301, 83311, 41983, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_48 : replay.1 29 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 426973, 8191] [41, 1663, 2131, 3301, 83311, 166783] = true :=
  (replay.2 29 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 426973, 8191] [41, 1663, 2131, 3301, 83311, 166783]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_49 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 426973] [41, 1663, 2131, 3301, 83311, 166783, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 426973] [41, 1663, 2131, 3301, 83311, 166783, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_50 : replay.1 30 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 8191] [41, 1663, 2131, 3301, 83311, 166783, 426973] = true :=
  (replay.2 30 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 8191] [41, 1663, 2131, 3301, 83311, 166783, 426973]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_51 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791] [41, 1663, 2131, 3301, 83311, 166783, 426973, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791] [41, 1663, 2131, 3301, 83311, 166783, 426973, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_52 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381] [41, 1663, 2131, 3301, 83311, 166783, 53791] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381] [41, 1663, 2131, 3301, 83311, 166783, 53791]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_53 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 8191] [41, 1663, 2131, 3301, 83311, 166783, 16381] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 8191] [41, 1663, 2131, 3301, 83311, 166783, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_54 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071] [41, 1663, 2131, 3301, 83311, 166783, 16381, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071] [41, 1663, 2131, 3301, 83311, 166783, 16381, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_55 : replay.1 31 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361, 16381, 8191] [41, 1663, 2131, 3301, 83311, 166783, 131071] = true :=
  (replay.2 31 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361, 16381, 8191] [41, 1663, 2131, 3301, 83311, 166783, 131071]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_56 : replay.1 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361, 16381] [41, 1663, 2131, 3301, 83311, 166783, 131071, 8191] = true :=
  (replay.2 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361, 16381] [41, 1663, 2131, 3301, 83311, 166783, 131071, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_57 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361] [41, 1663, 2131, 3301, 83311, 166783, 131071, 16381] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361] [41, 1663, 2131, 3301, 83311, 166783, 131071, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_58 : replay.1 23 [3, 5, 7, 13, 127, 163, 1303, 41983] [41, 1663, 2131, 3301, 83311, 166783, 131071, 3361] = true :=
  (replay.2 23 [3, 5, 7, 13, 127, 163, 1303, 41983] [41, 1663, 2131, 3301, 83311, 166783, 131071, 3361]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_59 : replay.1 28 [3, 5, 7, 13, 127, 163, 1303, 16381, 8191] [41, 1663, 2131, 3301, 83311, 166783, 41983] = true :=
  (replay.2 28 [3, 5, 7, 13, 127, 163, 1303, 16381, 8191] [41, 1663, 2131, 3301, 83311, 166783, 41983]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_60 : replay.1 26 [3, 5, 7, 13, 127, 163, 1303, 16381] [41, 1663, 2131, 3301, 83311, 166783, 41983, 8191] = true :=
  (replay.2 26 [3, 5, 7, 13, 127, 163, 1303, 16381] [41, 1663, 2131, 3301, 83311, 166783, 41983, 8191]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_61 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303, 17053] [41, 1663, 2131, 3301, 83311, 166783, 41983, 16381] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303, 17053] [41, 1663, 2131, 3301, 83311, 166783, 41983, 16381]).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem certificate_62 : replay.1 27 [3, 5, 7, 13, 127, 163, 1303] [41, 1663, 2131, 3301, 83311, 166783, 41983, 16381, 17053] = true :=
  (replay.2 27 [3, 5, 7, 13, 127, 163, 1303] [41, 1663, 2131, 3301, 83311, 166783, 41983, 16381, 17053]).trans (by decide +kernel)

private theorem close_cells {P : Finset ℕ} (hx : ∀ q ∈ [3, 5, 7, 13, 127, 163, 1303], q ∈ P)
    (hy : ∀ q ∈ [41, 1663, 2131, 3301], q ∉ P)
    (kill : ∀ (fuel : ℕ) (X Y : List ℕ), (∀ q ∈ X, q ∈ P) → (∀ q ∈ Y, q ∉ P) →
      X.Nodup → replay.1 fuel X Y = true → False) : False := by
  by_cases mem83311 : 83311 ∈ P
  · by_cases mem166783 : 166783 ∈ P
    · by_cases mem41983 : 41983 ∈ P
      · by_cases mem131071 : 131071 ∈ P
        · by_cases mem16381 : 16381 ∈ P
          · by_cases mem8191 : 8191 ∈ P
            · by_cases mem17053 : 17053 ∈ P
              · by_cases mem8527 : 8527 ∈ P
                · exact kill 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191, 17053, 8527] [41, 1663, 2131, 3301] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem131071) mem16381) mem8191) mem17053) mem8527) hy (by decide) (certificate_1 replay)
                · exact kill 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191, 17053] [41, 1663, 2131, 3301, 8527] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem131071) mem16381) mem8191) mem17053) (extend_members hy mem8527) (by decide) (certificate_2 replay)
              · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381, 8191] [41, 1663, 2131, 3301, 17053] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem131071) mem16381) mem8191) (extend_members hy mem17053) (by decide) (certificate_3 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 16381] [41, 1663, 2131, 3301, 8191] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem131071) mem16381) (extend_members hy mem8191) (by decide) (certificate_4 replay)
          · by_cases mem8191 : 8191 ∈ P
            · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071, 8191] [41, 1663, 2131, 3301, 16381] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem131071) mem8191) (extend_members hy mem16381) (by decide) (certificate_5 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 131071] [41, 1663, 2131, 3301, 16381, 8191] (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem131071) (extend_members (extend_members hy mem16381) mem8191) (by decide) (certificate_6 replay)
        · by_cases mem16381 : 16381 ∈ P
          · by_cases mem8191 : 8191 ∈ P
            · by_cases mem17053 : 17053 ∈ P
              · exact kill 30 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381, 8191, 17053] [41, 1663, 2131, 3301, 131071] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem16381) mem8191) mem17053) (extend_members hy mem131071) (by decide) (certificate_7 replay)
              · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381, 8191] [41, 1663, 2131, 3301, 131071, 17053] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem16381) mem8191) (extend_members (extend_members hy mem131071) mem17053) (by decide) (certificate_8 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 16381] [41, 1663, 2131, 3301, 131071, 8191] (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem16381) (extend_members (extend_members hy mem131071) mem8191) (by decide) (certificate_9 replay)
          · by_cases mem8191 : 8191 ∈ P
            · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983, 8191] [41, 1663, 2131, 3301, 131071, 16381] (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) mem8191) (extend_members (extend_members hy mem131071) mem16381) (by decide) (certificate_10 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 41983] [41, 1663, 2131, 3301, 131071, 16381, 8191] (extend_members (extend_members (extend_members hx mem83311) mem166783) mem41983) (extend_members (extend_members (extend_members hy mem131071) mem16381) mem8191) (by decide) (certificate_11 replay)
      · by_cases mem16381 : 16381 ∈ P
        · by_cases mem8191 : 8191 ∈ P
          · by_cases mem8527 : 8527 ∈ P
            · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381, 8191, 8527] [41, 1663, 2131, 3301, 41983] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem16381) mem8191) mem8527) (extend_members hy mem41983) (by decide) (certificate_12 replay)
            · exact kill 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381, 8191] [41, 1663, 2131, 3301, 41983, 8527] (extend_members (extend_members (extend_members (extend_members hx mem83311) mem166783) mem16381) mem8191) (extend_members (extend_members hy mem41983) mem8527) (by decide) (certificate_13 replay)
          · exact kill 26 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 16381] [41, 1663, 2131, 3301, 41983, 8191] (extend_members (extend_members (extend_members hx mem83311) mem166783) mem16381) (extend_members (extend_members hy mem41983) mem8191) (by decide) (certificate_14 replay)
        · by_cases mem8191 : 8191 ∈ P
          · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783, 8191] [41, 1663, 2131, 3301, 41983, 16381] (extend_members (extend_members (extend_members hx mem83311) mem166783) mem8191) (extend_members (extend_members hy mem41983) mem16381) (by decide) (certificate_15 replay)
          · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 166783] [41, 1663, 2131, 3301, 41983, 16381, 8191] (extend_members (extend_members hx mem83311) mem166783) (extend_members (extend_members (extend_members hy mem41983) mem16381) mem8191) (by decide) (certificate_16 replay)
    · by_cases mem41983 : 41983 ∈ P
      · by_cases mem131071 : 131071 ∈ P
        · by_cases mem8527 : 8527 ∈ P
          · by_cases mem17053 : 17053 ∈ P
            · by_cases mem16381 : 16381 ∈ P
              · exact kill 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527, 17053, 16381] [41, 1663, 2131, 3301, 166783] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem41983) mem131071) mem8527) mem17053) mem16381) (extend_members hy mem166783) (by decide) (certificate_17 replay)
              · exact kill 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527, 17053] [41, 1663, 2131, 3301, 166783, 16381] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem41983) mem131071) mem8527) mem17053) (extend_members (extend_members hy mem166783) mem16381) (by decide) (certificate_18 replay)
            · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071, 8527] [41, 1663, 2131, 3301, 166783, 17053] (extend_members (extend_members (extend_members (extend_members hx mem83311) mem41983) mem131071) mem8527) (extend_members (extend_members hy mem166783) mem17053) (by decide) (certificate_19 replay)
          · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 131071] [41, 1663, 2131, 3301, 166783, 8527] (extend_members (extend_members (extend_members hx mem83311) mem41983) mem131071) (extend_members (extend_members hy mem166783) mem8527) (by decide) (certificate_20 replay)
        · by_cases mem16381 : 16381 ∈ P
          · by_cases mem8191 : 8191 ∈ P
            · by_cases mem8527 : 8527 ∈ P
              · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381, 8191, 8527] [41, 1663, 2131, 3301, 166783, 131071] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem83311) mem41983) mem16381) mem8191) mem8527) (extend_members (extend_members hy mem166783) mem131071) (by decide) (certificate_21 replay)
              · exact kill 25 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381, 8191] [41, 1663, 2131, 3301, 166783, 131071, 8527] (extend_members (extend_members (extend_members (extend_members hx mem83311) mem41983) mem16381) mem8191) (extend_members (extend_members (extend_members hy mem166783) mem131071) mem8527) (by decide) (certificate_22 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 16381] [41, 1663, 2131, 3301, 166783, 131071, 8191] (extend_members (extend_members (extend_members hx mem83311) mem41983) mem16381) (extend_members (extend_members (extend_members hy mem166783) mem131071) mem8191) (by decide) (certificate_23 replay)
          · by_cases mem8191 : 8191 ∈ P
            · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983, 8191] [41, 1663, 2131, 3301, 166783, 131071, 16381] (extend_members (extend_members (extend_members hx mem83311) mem41983) mem8191) (extend_members (extend_members (extend_members hy mem166783) mem131071) mem16381) (by decide) (certificate_24 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311, 41983] [41, 1663, 2131, 3301, 166783, 131071, 16381, 8191] (extend_members (extend_members hx mem83311) mem41983) (extend_members (extend_members (extend_members (extend_members hy mem166783) mem131071) mem16381) mem8191) (by decide) (certificate_25 replay)
      · by_cases mem16381 : 16381 ∈ P
        · by_cases mem8191 : 8191 ∈ P
          · exact kill 29 [3, 5, 7, 13, 127, 163, 1303, 83311, 16381, 8191] [41, 1663, 2131, 3301, 166783, 41983] (extend_members (extend_members (extend_members hx mem83311) mem16381) mem8191) (extend_members (extend_members hy mem166783) mem41983) (by decide) (certificate_26 replay)
          · exact kill 26 [3, 5, 7, 13, 127, 163, 1303, 83311, 16381] [41, 1663, 2131, 3301, 166783, 41983, 8191] (extend_members (extend_members hx mem83311) mem16381) (extend_members (extend_members (extend_members hy mem166783) mem41983) mem8191) (by decide) (certificate_27 replay)
        · by_cases mem8191 : 8191 ∈ P
          · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 83311, 8191] [41, 1663, 2131, 3301, 166783, 41983, 16381] (extend_members (extend_members hx mem83311) mem8191) (extend_members (extend_members (extend_members hy mem166783) mem41983) mem16381) (by decide) (certificate_28 replay)
          · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 83311] [41, 1663, 2131, 3301, 166783, 41983, 16381, 8191] (extend_members hx mem83311) (extend_members (extend_members (extend_members (extend_members hy mem166783) mem41983) mem16381) mem8191) (by decide) (certificate_29 replay)
  · by_cases mem166783 : 166783 ∈ P
    · by_cases mem41983 : 41983 ∈ P
      · by_cases mem131071 : 131071 ∈ P
        · by_cases mem16381 : 16381 ∈ P
          · by_cases mem8191 : 8191 ∈ P
            · by_cases mem426973 : 426973 ∈ P
              · by_cases mem17053 : 17053 ∈ P
                · exact kill 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 426973, 17053] [41, 1663, 2131, 3301, 83311] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem16381) mem8191) mem426973) mem17053) (extend_members hy mem83311) (by decide) (certificate_30 replay)
                · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 426973] [41, 1663, 2131, 3301, 83311, 17053] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem16381) mem8191) mem426973) (extend_members (extend_members hy mem83311) mem17053) (by decide) (certificate_31 replay)
              · by_cases mem17053 : 17053 ∈ P
                · by_cases mem8527 : 8527 ∈ P
                  · exact kill 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 17053, 8527] [41, 1663, 2131, 3301, 83311, 426973] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem16381) mem8191) mem17053) mem8527) (extend_members (extend_members hy mem83311) mem426973) (by decide) (certificate_32 replay)
                  · exact kill 25 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191, 17053] [41, 1663, 2131, 3301, 83311, 426973, 8527] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem16381) mem8191) mem17053) (extend_members (extend_members (extend_members hy mem83311) mem426973) mem8527) (by decide) (certificate_33 replay)
                · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381, 8191] [41, 1663, 2131, 3301, 83311, 426973, 17053] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem16381) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem426973) mem17053) (by decide) (certificate_34 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 16381] [41, 1663, 2131, 3301, 83311, 8191] (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem16381) (extend_members (extend_members hy mem83311) mem8191) (by decide) (certificate_35 replay)
          · by_cases mem8191 : 8191 ∈ P
            · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071, 8191] [41, 1663, 2131, 3301, 83311, 16381] (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) mem8191) (extend_members (extend_members hy mem83311) mem16381) (by decide) (certificate_36 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 131071] [41, 1663, 2131, 3301, 83311, 16381, 8191] (extend_members (extend_members (extend_members hx mem166783) mem41983) mem131071) (extend_members (extend_members (extend_members hy mem83311) mem16381) mem8191) (by decide) (certificate_37 replay)
        · by_cases mem16381 : 16381 ∈ P
          · by_cases mem8191 : 8191 ∈ P
            · by_cases mem426973 : 426973 ∈ P
              · exact kill 30 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191, 426973] [41, 1663, 2131, 3301, 83311, 131071] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem16381) mem8191) mem426973) (extend_members (extend_members hy mem83311) mem131071) (by decide) (certificate_38 replay)
              · by_cases mem8527 : 8527 ∈ P
                · exact kill 29 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191, 8527] [41, 1663, 2131, 3301, 83311, 131071, 426973] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem16381) mem8191) mem8527) (extend_members (extend_members (extend_members hy mem83311) mem131071) mem426973) (by decide) (certificate_39 replay)
                · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381, 8191] [41, 1663, 2131, 3301, 83311, 131071, 426973, 8527] (extend_members (extend_members (extend_members (extend_members hx mem166783) mem41983) mem16381) mem8191) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem131071) mem426973) mem8527) (by decide) (certificate_40 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 16381] [41, 1663, 2131, 3301, 83311, 131071, 8191] (extend_members (extend_members (extend_members hx mem166783) mem41983) mem16381) (extend_members (extend_members (extend_members hy mem83311) mem131071) mem8191) (by decide) (certificate_41 replay)
          · by_cases mem8191 : 8191 ∈ P
            · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983, 8191] [41, 1663, 2131, 3301, 83311, 131071, 16381] (extend_members (extend_members (extend_members hx mem166783) mem41983) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem131071) mem16381) (by decide) (certificate_42 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 166783, 41983] [41, 1663, 2131, 3301, 83311, 131071, 16381, 8191] (extend_members (extend_members hx mem166783) mem41983) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem131071) mem16381) mem8191) (by decide) (certificate_43 replay)
      · by_cases mem16381 : 16381 ∈ P
        · by_cases mem8191 : 8191 ∈ P
          · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 16381, 8191] [41, 1663, 2131, 3301, 83311, 41983] (extend_members (extend_members (extend_members hx mem166783) mem16381) mem8191) (extend_members (extend_members hy mem83311) mem41983) (by decide) (certificate_44 replay)
          · exact kill 26 [3, 5, 7, 13, 127, 163, 1303, 166783, 16381] [41, 1663, 2131, 3301, 83311, 41983, 8191] (extend_members (extend_members hx mem166783) mem16381) (extend_members (extend_members (extend_members hy mem83311) mem41983) mem8191) (by decide) (certificate_45 replay)
        · by_cases mem8191 : 8191 ∈ P
          · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 166783, 8191] [41, 1663, 2131, 3301, 83311, 41983, 16381] (extend_members (extend_members hx mem166783) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem41983) mem16381) (by decide) (certificate_46 replay)
          · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 166783] [41, 1663, 2131, 3301, 83311, 41983, 16381, 8191] (extend_members hx mem166783) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem41983) mem16381) mem8191) (by decide) (certificate_47 replay)
    · by_cases mem41983 : 41983 ∈ P
      · by_cases mem131071 : 131071 ∈ P
        · by_cases mem16381 : 16381 ∈ P
          · by_cases mem53791 : 53791 ∈ P
            · by_cases mem426973 : 426973 ∈ P
              · by_cases mem8191 : 8191 ∈ P
                · exact kill 29 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 426973, 8191] [41, 1663, 2131, 3301, 83311, 166783] (extend_members (extend_members (extend_members (extend_members (extend_members (extend_members hx mem41983) mem131071) mem16381) mem53791) mem426973) mem8191) (extend_members (extend_members hy mem83311) mem166783) (by decide) (certificate_48 replay)
                · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 426973] [41, 1663, 2131, 3301, 83311, 166783, 8191] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem41983) mem131071) mem16381) mem53791) mem426973) (extend_members (extend_members (extend_members hy mem83311) mem166783) mem8191) (by decide) (certificate_49 replay)
              · by_cases mem8191 : 8191 ∈ P
                · exact kill 30 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791, 8191] [41, 1663, 2131, 3301, 83311, 166783, 426973] (extend_members (extend_members (extend_members (extend_members (extend_members hx mem41983) mem131071) mem16381) mem53791) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem166783) mem426973) (by decide) (certificate_50 replay)
                · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381, 53791] [41, 1663, 2131, 3301, 83311, 166783, 426973, 8191] (extend_members (extend_members (extend_members (extend_members hx mem41983) mem131071) mem16381) mem53791) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem426973) mem8191) (by decide) (certificate_51 replay)
            · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 16381] [41, 1663, 2131, 3301, 83311, 166783, 53791] (extend_members (extend_members (extend_members hx mem41983) mem131071) mem16381) (extend_members (extend_members (extend_members hy mem83311) mem166783) mem53791) (by decide) (certificate_52 replay)
          · by_cases mem8191 : 8191 ∈ P
            · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071, 8191] [41, 1663, 2131, 3301, 83311, 166783, 16381] (extend_members (extend_members (extend_members hx mem41983) mem131071) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem166783) mem16381) (by decide) (certificate_53 replay)
            · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 131071] [41, 1663, 2131, 3301, 83311, 166783, 16381, 8191] (extend_members (extend_members hx mem41983) mem131071) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem16381) mem8191) (by decide) (certificate_54 replay)
        · by_cases mem3361 : 3361 ∈ P
          · by_cases mem16381 : 16381 ∈ P
            · by_cases mem8191 : 8191 ∈ P
              · exact kill 31 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361, 16381, 8191] [41, 1663, 2131, 3301, 83311, 166783, 131071] (extend_members (extend_members (extend_members (extend_members hx mem41983) mem3361) mem16381) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem166783) mem131071) (by decide) (certificate_55 replay)
              · exact kill 24 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361, 16381] [41, 1663, 2131, 3301, 83311, 166783, 131071, 8191] (extend_members (extend_members (extend_members hx mem41983) mem3361) mem16381) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem131071) mem8191) (by decide) (certificate_56 replay)
            · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 41983, 3361] [41, 1663, 2131, 3301, 83311, 166783, 131071, 16381] (extend_members (extend_members hx mem41983) mem3361) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem131071) mem16381) (by decide) (certificate_57 replay)
          · exact kill 23 [3, 5, 7, 13, 127, 163, 1303, 41983] [41, 1663, 2131, 3301, 83311, 166783, 131071, 3361] (extend_members hx mem41983) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem131071) mem3361) (by decide) (certificate_58 replay)
      · by_cases mem16381 : 16381 ∈ P
        · by_cases mem8191 : 8191 ∈ P
          · exact kill 28 [3, 5, 7, 13, 127, 163, 1303, 16381, 8191] [41, 1663, 2131, 3301, 83311, 166783, 41983] (extend_members (extend_members hx mem16381) mem8191) (extend_members (extend_members (extend_members hy mem83311) mem166783) mem41983) (by decide) (certificate_59 replay)
          · exact kill 26 [3, 5, 7, 13, 127, 163, 1303, 16381] [41, 1663, 2131, 3301, 83311, 166783, 41983, 8191] (extend_members hx mem16381) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem41983) mem8191) (by decide) (certificate_60 replay)
        · by_cases mem17053 : 17053 ∈ P
          · exact kill 27 [3, 5, 7, 13, 127, 163, 1303, 17053] [41, 1663, 2131, 3301, 83311, 166783, 41983, 16381] (extend_members hx mem17053) (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem41983) mem16381) (by decide) (certificate_61 replay)
          · exact kill 27 [3, 5, 7, 13, 127, 163, 1303] [41, 1663, 2131, 3301, 83311, 166783, 41983, 16381, 17053] hx (extend_members (extend_members (extend_members (extend_members (extend_members hy mem83311) mem166783) mem41983) mem16381) mem17053) (by decide) (certificate_62 replay)

end Certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem one_of_three {n : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (only41 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41)
    (exp41 : n.factorization 41 % 32 = 0) (a4 : padicValNat 2 n % 4 = 2)
    (large : 64 ≤ padicValNat 2 n)
    (core : ∀ q ∈ ({7,13,127,163,1303} : Finset ℕ), q ∣ n) :
    1663 ∣ n ∨ 2131 ∣ n ∨ 3301 ∣ n := by
  obtain ⟨P,m,K,K',C,initial,mem⟩ := OMA.ZR12S.setup2 un (by norm_num : Nat.Prime 41) (by decide) only41 exp41 a4 large
  by_contra! absent
  let X : List ℕ := [3,5,7,13,127,163,1303]
  let Y : List ℕ := [41,1663,2131,3301]
  have state : (∀ r ∈ X, r ∈ P) ∧ X.Nodup ∧ (∀ r ∈ Y, r ∉ P) ∧ ∀ r ∈ P, r < 3 → r ∈ X := by
    refine ⟨?_,by decide,?_,?_⟩
    · intro r hr
      simp only [X,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact initial.1 3 (by decide)
      · exact initial.1 5 (by decide)
      all_goals apply (mem _).mpr; exact ⟨by norm_num,core _ (by decide),by decide,by decide⟩
    · intro r hr hP
      have data := (mem r).mp hP
      simp only [Y,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact data.2.2.2 rfl
      · exact absent.1 data.2.1
      · exact absent.2.1 data.2.1
      · exact absent.2.2 data.2.1
    · intro r hr hlt
      have data := (mem r).mp hr
      have lower := data.1.two_le
      exact False.elim (data.2.2.1 (Nat.le_antisymm (Nat.le_of_lt_succ hlt) lower))
  apply close_cells (replay:=⟨fun fuel X Y => ((show ℕ → List ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool from fun z core k => Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih X Y N O S Pi l => (fun Pi S => Nat.ble (2 * Pi) S) Pi S || (fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3))) z O S Pi N || core.all (fun c => (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) c X) ||
          match (fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
          | none => some v
          | some u => some (min v u)) l) l with
          | none => none
          | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k) X Y (l.length + 1) l with
          | none => ih X Y (2 * N - 1) O S Pi ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z O (2 * N - 1))
          | some (y, r) => ih (y :: X) Y y ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) ((y + 1) * S) (y * Pi) ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) y) && ih X (y :: Y) N O S Pi r) k) 41 [0] fuel X Y 3 ((show List ℕ → List ℕ from fun X => X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))) X) ((show List ℕ → ℕ from fun X => (X.map (fun x => x + 1)).prod) X) X.prod ((show ℕ → List ℕ → ℕ → List ℕ from fun z X N => (fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun X => X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))) X) N) 41 X 3)),fun _ _ _ => rfl⟩) state.1 state.2.2.1
  intro fuel included excluded inside outside nodup cert
  exact OMA.ZR12S.chunk_sound (z:=41) (m:=m) (K:=K) (K':=K') (P:=P)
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
        (lowOkA := ⟨fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3)),
          fun _ _ _ _ _ => rfl⟩)
        (search := ⟨fun z core k => Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih X Y N O S Pi l => (fun Pi S => Nat.ble (2 * Pi) S) Pi S || (fun z O S Pi N => Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) * z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) * (z ^ ((fun z N => ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length) z N + 1) - 3))) z O S Pi N || core.all (fun c => (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) c X) ||
          match (fun X Y k => Nat.rec (motive := fun _ => List ℕ → Option (ℕ × List ℕ)) (fun _ => none) (fun _ ih l => match (fun l => List.rec (motive := fun _ => Option ℕ) none (fun v _ ih => match ih with
          | none => some v
          | some u => some (min v u)) l) l with
          | none => none
          | some v => if (fun X Y v => v == 0 || (fun v => [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) || (Nat.blt v (2 ^ 64) && ((fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && (fun v k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % v) (fun _ ih b e => (ih b (e / 256)) ^ 256 * b ^ (e % 256) % v) k) v 8 3 (v - 1) != 1 % v)))) v || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v X || (fun v l => List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq v x || ih) l) v Y) X Y v then ih (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) k) X Y (l.length + 1) l with
          | none => ih X Y (2 * N - 1) O S Pi ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z O (2 * N - 1))
          | some (y, r) => ih (y :: X) Y y ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) ((y + 1) * S) (y * Pi) ((fun z O N => (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j => ((fun N l => List.rec (motive := fun _ => List ℕ) [1] (fun c _ ih => ih ++ (ih.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) l) (N / z ^ j) O).map (fun d => 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))) z ((fun y X O => (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++ O.filter (fun c => (y + 1) % c != 0)) y X O) y) && ih X (y :: Y) N O S Pi r) k,
          fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩)
        C [0] (fun h0 => Nat.not_prime_zero ((mem 0).mp (h0 0 (by decide))).1)
        fuel included excluded 3 (by decide) cert ⟨inside,nodup,outside,fun r hr hlt =>
          False.elim (((mem r).mp hr).2.2.1 (Nat.le_antisymm (Nat.le_of_lt_succ hlt) ((mem r).mp hr).1.two_le))⟩

theorem three_not_dvd_half {n r : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (only41 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41)
    (a4 : padicValNat 2 n % 4 = 2) (rp : r.Prime) (r2 : r ≠ 2) (r41 : r ≠ 41)
    (rn : r ∣ n) (shift : 13 ∣ r+1) : ¬3 ∣ padicValNat 2 n / 2 := by
  intro three
  let a := padicValNat 2 n
  have mod12 : a % 12 = 6 := by dsimp [a]; omega
  have exponent : a = 6*(2*(a/12)+1) := by omega
  have lift := (show Odd (2*(a/12)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow ((2:ℕ)^6) 1
  have seed : 13 ∣ 1+2^n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two,add_comm]
    change 13 ∣ 2^a+1
    rw [exponent,pow_mul]
    exact (by decide : 13 ∣ 2^6+1).trans (by simpa only [one_pow] using lift)
  have dn : 2 ∣ n := dvd_of_one_le_padicValNat (p:=2) (n:=n) (by omega)
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dn,un.2.ne'⟩
  have mr := Nat.mem_primeFactors.mpr ⟨rp,rn,un.2.ne'⟩
  have simple := (simple_of_unique_repeated un.2.ne' only41).2 r mr r2 r41
  have left : (1+2^n.factorization 2)*(1+r^n.factorization r) ∣ 2*n := by
    rw [← prod_eq_two_mul un, ← Finset.mul_prod_erase _ _ m2,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨r2,mr⟩), ← mul_assoc]
    exact dvd_mul_right _ _
  have second : 13 ∣ 1+r^n.factorization r := by simpa [simple,add_comm] using shift
  have sq : 13^2 ∣ n := (by decide : Nat.Coprime (13^2) 2).dvd_of_dvd_mul_left
    (show 13^2 ∣ 2*n by simpa only [pow_two] using (mul_dvd_mul seed second).trans left)
  exact (by decide : (13:ℕ) ≠ 41) ((only41 13).mp ⟨by norm_num,by decide,sq⟩)

private theorem no_square_source {q b : ℕ} (hp : q.Prime) (hm : q%4=3)
    (sq : IsSquare (b : ZMod q)) (j : ℕ) : ¬q ∣ 1+b^j := by
  letI : Fact q.Prime := ⟨hp⟩
  intro hit
  have zero := (ZMod.natCast_eq_zero_iff (1+b^j) q).mpr hit
  push_cast at zero
  have minus : (b : ZMod q)^j = -1 := eq_neg_of_add_eq_zero_right zero
  exact (ZMod.exists_sq_eq_neg_one_iff.mp (minus ▸ sq.pow j)) hm

/-- Both 127 and 1303 divide a simple-prime successor; neither can come from 2 or 41. -/
theorem simple_sources {n : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (only41 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41)
    (core : ∀ q ∈ ({7,13,127,163,1303} : Finset ℕ), q ∣ n) :
    ∀ q ∈ ({127,1303} : Finset ℕ), ∃ s ∈ n.primeFactors,
      s ≠ 2 ∧ n.factorization s = 1 ∧ 2*q ∣ s+1 := by
  intro q hq
  have choices : q=127 ∨ q=1303 := by simpa using hq
  have prime : q.Prime := by rcases choices with rfl | rfl <;> norm_num
  have mod4 : q%4=3 := by rcases choices with rfl | rfl <;> decide
  have qn : q ∣ n := core q (by rcases choices with rfl | rfl <;> decide)
  have twoSq : IsSquare (2 : ZMod q) := by
    rcases choices with rfl | rfl
    · exact ⟨16,by decide⟩
    · exact ⟨551,by decide⟩
  have fortyOneSq : IsSquare (41 : ZMod q) := by
    rcases choices with rfl | rfl
    · exact ⟨26,by decide⟩
    · exact ⟨282,by decide⟩
  have hit := dvd_mul_of_dvd_right qn 2
  rw [← prod_eq_two_mul un] at hit
  obtain ⟨s,hs,fromS⟩ := (prime.prime.dvd_finsetProd_iff _).mp hit
  have s2 : s ≠ 2 := by rintro rfl; exact no_square_source prime mod4 twoSq _ fromS
  have s41 : s ≠ 41 := by rintro rfl; exact no_square_source prime mod4 fortyOneSq _ fromS
  have simple := (simple_of_unique_repeated un.2.ne' only41).2 s hs s2 s41
  have odd := (Nat.prime_of_mem_primeFactors hs).odd_of_ne_two s2
  have cop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (prime.odd_of_ne_two (by omega))
  exact ⟨s,hs,s2,simple,cop.mul_dvd_of_dvd_of_dvd (by obtain ⟨k,hk⟩ := odd; omega)
    (by simpa only [simple,pow_one,add_comm] using fromS)⟩

theorem unique_supplier {n s w : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (only41 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41)
    (hs : s ∈ n.primeFactors) (hw : w ∈ n.primeFactors)
    (sv : n.factorization s=1) (wv : n.factorization w=1)
    (ds : 13 ∣ s+1) (dw : 13 ∣ w+1) : s=w := by
  by_contra ne
  have pair : (1+s^n.factorization s)*(1+w^n.factorization w) ∣ 2*n := by
    rw [← prod_eq_two_mul un, ← Finset.mul_prod_erase _ _ hs,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm ne,hw⟩), ← mul_assoc]
    exact dvd_mul_right _ _
  have hit : 13*13 ∣ 2*n := (mul_dvd_mul (show 13 ∣ 1+s^n.factorization s by simpa [sv,add_comm] using ds)
    (show 13 ∣ 1+w^n.factorization w by simpa [wv,add_comm] using dw)).trans pair
  have sq : 13^2 ∣ n := (by decide : Nat.Coprime (13^2) 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hit)
  exact (by decide : (13:ℕ) ≠ 41) ((only41 13).mp ⟨by norm_num,by decide,sq⟩)

private theorem lock_thirteen {n r : ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (only41 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41)
    (rp : r.Prime) (r2 : r ≠ 2) (r41 : r ≠ 41) (rn : r ∣ n) (rs : 13 ∣ r+1) :
    ∀ w ∈ n.primeFactors, w ≠ 2 → w ≠ 41 → (13 ∣ w+1 ↔ w=r) := by
  have vals := (simple_of_unique_repeated un.2.ne' only41).2
  have mr := Nat.mem_primeFactors.mpr ⟨rp,rn,un.2.ne'⟩
  intro w mw w2 w41
  exact ⟨fun dw => unique_supplier un only41 mw mr (vals w mw w2 w41) (vals r mr r2 r41) dw rs,
    fun eq => eq ▸ rs⟩

/-- Bound the least prime factor when 1663 is the unique simple supplier of 13. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) → n.factorization 41 % 32=0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4=2 →
    (∀ q ∈ ({7,13,127,163,1303} : Finset ℕ), q ∣ n) → 64 ≤ padicValNat 2 n →
    1663 ∣ n → (∀ w ∈ n.primeFactors, w ≠ 2 → w ≠ 41 → (13 ∣ w+1 ↔ w=1663)) →
    (∀ q ∈ ({127,1303} : Finset ℕ), ∃ s ∈ n.primeFactors, s ≠ 2 ∧ n.factorization s=1 ∧ 2*q ∣ s+1) →
    let t := padicValNat 2 n / 2
    ¬3 ∣ t → t.minFac % 8=3 → t.minFac ≤ B

/-- Bound the least prime factor when 2131 is the unique simple supplier of 13. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) → n.factorization 41 % 32=0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4=2 →
    (∀ q ∈ ({7,13,127,163,1303} : Finset ℕ), q ∣ n) → 64 ≤ padicValNat 2 n →
    2131 ∣ n → (∀ w ∈ n.primeFactors, w ≠ 2 → w ≠ 41 → (13 ∣ w+1 ↔ w=2131)) →
    (∀ q ∈ ({127,1303} : Finset ℕ), ∃ s ∈ n.primeFactors, s ≠ 2 ∧ n.factorization s=1 ∧ 2*q ∣ s+1) →
    let t := padicValNat 2 n / 2
    ¬3 ∣ t → t.minFac % 8=3 → t.minFac ≤ B

/-- Bound the least prime factor when 3301 is the unique simple supplier of 13. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) → n.factorization 41 % 32=0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4=2 →
    (∀ q ∈ ({7,13,127,163,1303} : Finset ℕ), q ∣ n) → 64 ≤ padicValNat 2 n →
    3301 ∣ n → (∀ w ∈ n.primeFactors, w ≠ 2 → w ≠ 41 → (13 ∣ w+1 ↔ w=3301)) →
    (∀ q ∈ ({127,1303} : Finset ℕ), ∃ s ∈ n.primeFactors, s ≠ 2 ∧ n.factorization s=1 ∧ 2*q ∣ s+1) →
    let t := padicValNat 2 n / 2
    ¬3 ∣ t → t.minFac % 8=3 → t.minFac ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩ ⟨b₃,h₃⟩
  let B := max 31 (max b₁ (max b₂ b₃))
  refine ⟨B,?_⟩
  intro n un only41 he h20 h28 h4 core
  let t := padicValNat 2 n / 2
  change (if 3 ∣ t then t/3 else t).minFac % 8=3 → (if 3 ∣ t then t/3 else t).minFac ≤ B
  intro residue
  by_cases large : 64 ≤ padicValNat 2 n
  · have sources := simple_sources un only41 core
    have step (r b : ℕ) (pr : r.Prime) (r2 : r ≠ 2) (r41 : r ≠ 41) (shift : 13 ∣ r+1)
        (hcase : r ∣ n → (∀ w ∈ n.primeFactors, w ≠ 2 → w ≠ 41 → (13 ∣ w+1 ↔ w=r)) →
          (∀ q ∈ ({127,1303} : Finset ℕ), ∃ s ∈ n.primeFactors, s ≠ 2 ∧ n.factorization s=1 ∧ 2*q ∣ s+1) →
          ¬3 ∣ t → t.minFac % 8=3 → t.minFac ≤ b)
        (hb : b ≤ B) (hit : r ∣ n) : (if 3 ∣ t then t/3 else t).minFac ≤ B := by
      have noThree := three_not_dvd_half un only41 h4 pr r2 r41 hit shift
      have ht : ¬3 ∣ t := noThree
      rw [if_neg ht] at residue ⊢
      exact (hcase hit (lock_thirteen un only41 pr r2 r41 hit shift) sources ht residue).trans hb
    rcases one_of_three un only41 he h4 large core with h | h | h
    · exact step 1663 b₁ (by norm_num) (by decide) (by decide) (by decide) (h₁ n un only41 he h20 h28 h4 core large) ((le_max_left ..).trans (le_max_right ..)) h
    · exact step 2131 b₂ (by norm_num) (by decide) (by decide) (by decide) (h₂ n un only41 he h20 h28 h4 core large) ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) h
    · exact step 3301 b₃ (by norm_num) (by decide) (by decide) (by decide) (h₃ n un only41 he h20 h28 h4 core large) ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))) h
  · let u := if 3 ∣ t then t/3 else t
    have small : u ≤ 31 := by dsimp [u,t]; split_ifs <;> omega
    have bound : u.minFac ≤ 31 := by
      rcases Nat.eq_zero_or_pos u with zero | pos
      · simp [zero]
      · exact (Nat.minFac_le pos).trans small
    exact bound.trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2
