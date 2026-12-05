import OMAReductions.R_oeis_a087677_R1

/-!
Lift the 32 unresolved residue classes in the target from modulus 729 to 6561.
The kernel checks which of the 288 lifts acquire an integer orbit value at step
6 or 7. The remaining lifts form the two independent hypotheses below.
-/

namespace OMA.R_oeis_a087677_R1_H1_R1

open OMA.R_oeis_a087677_R1

private theorem transfer (n j : ℕ) (hj : j ≤ 7)
    (hz : ((fun x : ℕ => (n % 6561)*x/3)^[j] 1) % 3 = 0) :
    ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[j] ((n : ℚ)/3)).den = 1 := by
  have hm : n ≡ n%6561 [MOD 6561] := by simp [Nat.ModEq]
  have hpow : (3:ℕ)^(1+j) ∣ 6561 := by
    rw [show (6561:ℕ) = 3^8 by decide]
    exact pow_dvd_pow _ (by omega)
  have he := e_modEq j 1 n (n%6561) (hm.of_dvd hpow)
  have hzero : ((fun x : ℕ => n*x/3)^[j] 1) % 3 = 0 := by
    simpa only [Nat.ModEq, pow_one, hz] using he
  rw [orbit_eq]
  exact den_one _ (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hzero) _)

private theorem class4 (j : Fin 9) :
    let s := 4 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [4, 733, 2191, 5107] := by
  revert j
  decide +kernel

private theorem class13 (j : Fin 9) :
    let s := 13 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [13, 742, 2200, 5116] := by
  revert j
  decide +kernel

private theorem class34 (j : Fin 9) :
    let s := 34 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1492, 2221, 4408, 5866] := by
  revert j
  decide +kernel

private theorem class40 (j : Fin 9) :
    let s := 40 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [769, 3685, 5143, 5872] := by
  revert j
  decide +kernel

private theorem class61 (j : Fin 9) :
    let s := 61 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [790, 1519, 3706, 5164] := by
  revert j
  decide +kernel

private theorem class124 (j : Fin 9) :
    let s := 124 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [124, 1582, 3769, 4498] := by
  revert j
  decide +kernel

private theorem class193 (j : Fin 9) :
    let s := 193 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [922, 1651, 3109, 6025] := by
  revert j
  decide +kernel

private theorem class196 (j : Fin 9) :
    let s := 196 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [196, 2383, 3841, 6028] := by
  revert j
  decide +kernel

private theorem class202 (j : Fin 9) :
    let s := 202 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [202, 1660, 2389, 3847] := by
  revert j
  decide +kernel

private theorem class247 (j : Fin 9) :
    let s := 247 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [976, 2434, 3163, 4621] := by
  revert j
  decide +kernel

private theorem class256 (j : Fin 9) :
    let s := 256 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [256, 985, 2443, 5359] := by
  revert j
  decide +kernel

private theorem class274 (j : Fin 9) :
    let s := 274 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [274, 1732, 2461, 3919] := by
  revert j
  decide +kernel

private theorem class277 (j : Fin 9) :
    let s := 277 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [277, 2464, 3922, 6109] := by
  revert j
  decide +kernel

private theorem class313 (j : Fin 9) :
    let s := 313 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1042, 3229, 3958, 6145] := by
  revert j
  decide +kernel

private theorem class328 (j : Fin 9) :
    let s := 328 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1057, 3973, 5431, 6160] := by
  revert j
  decide +kernel

private theorem class337 (j : Fin 9) :
    let s := 337 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1066, 3982, 5440, 6169] := by
  revert j
  decide +kernel

private theorem class385 (j : Fin 9) :
    let s := 385 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [385, 2572, 3301, 5488] := by
  revert j
  decide +kernel

private theorem class439 (j : Fin 9) :
    let s := 439 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [439, 1897, 4084, 4813] := by
  revert j
  decide +kernel

private theorem class445 (j : Fin 9) :
    let s := 445 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [445, 1903, 2632, 4090] := by
  revert j
  decide +kernel

private theorem class448 (j : Fin 9) :
    let s := 448 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1177, 1906, 4093, 5551] := by
  revert j
  decide +kernel

private theorem class475 (j : Fin 9) :
    let s := 475 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1933, 3391, 5578, 6307] := by
  revert j
  decide +kernel

private theorem class517 (j : Fin 9) :
    let s := 517 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [2704, 4162, 4891, 6349] := by
  revert j
  decide +kernel

private theorem class526 (j : Fin 9) :
    let s := 526 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [526, 3442, 4900, 5629] := by
  revert j
  decide +kernel

private theorem class547 (j : Fin 9) :
    let s := 547 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [547, 2734, 3463, 5650] := by
  revert j
  decide +kernel

private theorem class556 (j : Fin 9) :
    let s := 556 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [2014, 3472, 5659, 6388] := by
  revert j
  decide +kernel

private theorem class571 (j : Fin 9) :
    let s := 571 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1300, 2029, 3487, 6403] := by
  revert j
  decide +kernel

private theorem class580 (j : Fin 9) :
    let s := 580 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1309, 4225, 5683, 6412] := by
  revert j
  decide +kernel

private theorem class610 (j : Fin 9) :
    let s := 610 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1339, 2068, 4255, 5713] := by
  revert j
  decide +kernel

private theorem class628 (j : Fin 9) :
    let s := 628 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [628, 1357, 3544, 5002] := by
  revert j
  decide +kernel

private theorem class679 (j : Fin 9) :
    let s := 679 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [679, 3595, 5053, 5782] := by
  revert j
  decide +kernel

private theorem class691 (j : Fin 9) :
    let s := 691 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1420, 3607, 4336, 6523] := by
  revert j
  decide +kernel

private theorem class718 (j : Fin 9) :
    let s := 718 + 729*j.val
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [1447, 2176, 4363, 5821] := by
  revert j
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem classify (s : ℕ) (hs : s < 6561) (hsmall : s%729 ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385, 439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718]) :
    (((fun x : ℕ => s*x/3)^[6] 1) % 3 = 0 ∨
      ((fun x : ℕ => s*x/3)^[7] 1) % 3 = 0) ∨ s ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169] ∨ s ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821] := by
  let j : Fin 9 := ⟨s/729, by omega⟩
  have he : s = s%729 + 729*j.val := by dsimp [j]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
  rw [he]
  rcases hsmall with hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall | hsmall
  · rw [hsmall]
    rcases class4 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([4, 733, 2191, 5107] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class13 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([13, 742, 2200, 5116] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class34 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([1492, 2221, 4408, 5866] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class40 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([769, 3685, 5143, 5872] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class61 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([790, 1519, 3706, 5164] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class124 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([124, 1582, 3769, 4498] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class193 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([922, 1651, 3109, 6025] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class196 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([196, 2383, 3841, 6028] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class202 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([202, 1660, 2389, 3847] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class247 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([976, 2434, 3163, 4621] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class256 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([256, 985, 2443, 5359] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class274 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([274, 1732, 2461, 3919] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class277 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([277, 2464, 3922, 6109] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class313 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([1042, 3229, 3958, 6145] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class328 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([1057, 3973, 5431, 6160] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class337 j with h | h
    · exact Or.inl h
    · right
      left
      have cover : ([1066, 3982, 5440, 6169] : List ℕ).all
          (fun t => decide (t ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class385 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([385, 2572, 3301, 5488] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class439 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([439, 1897, 4084, 4813] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class445 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([445, 1903, 2632, 4090] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class448 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1177, 1906, 4093, 5551] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class475 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1933, 3391, 5578, 6307] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class517 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([2704, 4162, 4891, 6349] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class526 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([526, 3442, 4900, 5629] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class547 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([547, 2734, 3463, 5650] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class556 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([2014, 3472, 5659, 6388] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class571 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1300, 2029, 3487, 6403] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class580 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1309, 4225, 5683, 6412] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class610 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1339, 2068, 4255, 5713] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class628 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([628, 1357, 3544, 5002] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class679 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([679, 3595, 5053, 5782] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class691 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1420, 3607, 4336, 6523] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)
  · rw [hsmall]
    rcases class718 j with h | h
    · exact Or.inl h
    · right
      right
      have cover : ([1447, 2176, 4363, 5821] : List ℕ).all
          (fun t => decide (t ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821])) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cover _ h)

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n%6561 ∈ [4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872, 790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028, 202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919, 277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169] →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1

def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n%6561 ∈ [385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551, 1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650, 2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713, 628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821] →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1

theorem main : H1 → H2 → OMA.R_oeis_a087677_R1.H1 := by
  intro h1 h2 n hn hr
  have hm : n%6561%729 = n%729 := by omega
  rcases classify (n%6561) (by omega) (hm.symm ▸ hr) with (h | h) | h | h
  · exact ⟨6, transfer n 6 (by decide) h⟩
  · exact ⟨7, transfer n 7 (by decide) h⟩
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a087677_R1_H1_R1
