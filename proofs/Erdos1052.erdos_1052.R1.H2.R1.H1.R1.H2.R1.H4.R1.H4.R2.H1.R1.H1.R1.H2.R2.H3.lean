import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H1.R1.H2.R2.H3 (z = 41 core).
-- The verified search of the reduction (chunk_sound, credit @Kay0k1 and @aroth01) is run from the state
-- X = [3, 5, 7, 13, 127, 163, 1303] (the core is forced) and Y = 41 together with the 51 primes
-- q = 12 mod 13 with 103 <= q < 4549, which cannot divide n because every 13-supplier is at least 4549.

open OMA.ZW8S

set_option maxHeartbeats 0 in
theorem OMA.Erdos1052Core41.core41b {m K K' : ℕ} {P : Finset ℕ}
    (C : ((41 : ℕ).Prime ∧ 5 ≤ (41 : ℕ) ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℕ) : ℚ) / ((K : ℕ) : ℚ) ≤ ((((41 : ℕ) : ℕ) : ℚ) ^ 8 + 1) / (((41 : ℕ) : ℕ) : ℚ) ^ 8 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (41 : ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (41 : ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ (41 : ℕ) → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ 64 ≤ m)) (hh : (∀ c ∈ ([0] : List ℕ), c ∈ P) → False) (hSt : ((∀ x₁ ∈ ([3, 5, 7, 13, 127, 163, 1303] : List ℕ), x₁ ∈ P) ∧ ([3, 5, 7, 13, 127, 163, 1303] : List ℕ).Nodup ∧ (∀ y₁ ∈ ([41, 103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] : List ℕ), y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < 3 → p₁ ∈ ([3, 5, 7, 13, 127, 163, 1303] : List ℕ))) : False :=
  chunk_sound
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
    C [0] hh 100000 [3, 5, 7, 13, 127, 163, 1303] [41, 103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] 3 (by norm_num) (by decide +kernel) hSt

set_option maxHeartbeats 0 in

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R2.H3 := by
  refine ⟨63, ?_⟩
  intro n h z hz hS he ha4 _ _ _ _ _ _ u _ _ _ _ _ hsup hcore
  have hz41 : z = 41 := by simpa using hz
  subst hz41
  by_contra hB
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨P, m, K, K', C, hSt, hPn⟩ := OMA.ZW8S.setup2 h (by norm_num) (by norm_num) hS he ha4 hm
  have hcoreP : ∀ p ∈ ([7, 13, 127, 163, 1303] : List ℕ), p ∈ P := by
    intro p hp
    have hp' : p ∈ ({7, 13, 127, 163, 1303} : Finset ℕ) := by simpa using hp
    have hpr : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hne : p ≠ 2 ∧ p ≠ 41 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (hPn p).mpr ⟨hpr, hcore p hp', hne.1, hne.2⟩
  have hexcl_facts : ∀ q ∈ ([103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] : List ℕ), 103 ≤ q ∧ 13 ∣ q + 1 ∧ q < 4549 ∧ q ≠ 41 := by decide
  have hexcl : ∀ q ∈ ([103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] : List ℕ), q ∉ P := by
    intro q hq hqP
    obtain ⟨hqp, hqn, _, hqz⟩ := (hPn q).mp hqP
    obtain ⟨h1, h2, h3, _⟩ := hexcl_facts q hq
    have := hsup q hqp hqn hqz h1 h2
    omega
  have hSt0 : (∀ x₁ ∈ ([3, 5, 7, 13, 127, 163, 1303] : List ℕ), x₁ ∈ P) ∧ ([3, 5, 7, 13, 127, 163, 1303] : List ℕ).Nodup ∧
      (∀ y₁ ∈ ([41, 103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] : List ℕ), y₁ ∉ P) ∧ ∀ p₁ ∈ P, p₁ < 3 → p₁ ∈ ([3, 5, 7, 13, 127, 163, 1303] : List ℕ) := by
    refine ⟨?_, by decide, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | hx
      · exact hSt.1 3 (by simp)
      · exact hSt.1 5 (by simp)
      · exact hcoreP x (by simpa using hx)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hSt.2.2.1 41 (by simp)
      · exact hexcl y hy'
    · intro p hp hp3
      have := hSt.2.2.2 p hp hp3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
  exact OMA.Erdos1052Core41.core41b C (fun hc => Nat.not_prime_zero ((hPn 0).mp (hc 0 (by simp))).1) hSt0
