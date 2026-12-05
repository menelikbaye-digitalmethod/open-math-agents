import OMAStatements.S_oeis_a232559

open OMA.S_oeis_a232559 Nat

namespace TreeProof

private abbrev row (k : ℕ) := level k false []

private theorem pref (k : ℕ) (s : Bool) (u v : List Bool) :
    level k s (u ++ v) = (level k s v).map (u ++ ·) := by
  induction k generalizing s v with
  | zero => cases s <;> simp [level, List.append_assoc]
  | succ k ih =>
    cases s
    · exact ih true v
    · simp only [level, List.append_assoc, List.map_append]
      rw [ih false, ih true]

private theorem splitRow (k : ℕ) :
    row (k+2) = (row k).map (true :: ·) ++ (row (k+1)).map (false :: ·) := by
  change level k false ([true] ++ []) ++ level k true ([false] ++ []) = _
  rw [pref k false [true] [], pref k true [false] []]
  rfl

private theorem rowSize : ∀ k, (row k).length = fib (k+1)
  | 0 => rfl
  | 1 => rfl
  | k+2 => by
    rw [splitRow, List.length_append, List.length_map, List.length_map, rowSize k, rowSize (k+1)]
    exact fib_add_two.symm

private theorem genAt (k i : ℕ) (hi : i < fib (k+1)) :
    generation (fib (k+2)+i) = k+1 := by
  have lo : k+2 ≤ greatestFib (fib (k+2)+i) := le_greatestFib.mpr (by omega)
  have hi' : greatestFib (fib (k+2)+i) < k+3 := greatestFib_lt.mpr (by
    rw [show fib (k+3) = fib (k+1) + fib (k+2) from fib_add_two]; omega)
  unfold generation
  omega

private abbrev flipWord (n : ℕ) := (digits348366 n).reverse.map Bool.not

private theorem step (n p : ℕ) (hn : 1 < n) (hp : p < n)
    (eqp : n - fib (generation n) = p) :
    flipWord n = (!(decide ((generation n - generation p) % 2 = 1))) :: flipWord p := by
  unfold flipWord
  rw [digits348366.eq_def n]
  simp [show ¬ n ≤ 1 by omega, eqp, hp]

private theorem digitsOne : digits348366 1 = [] := by
  rw [digits348366.eq_def]; simp

private theorem entry : ∀ k i, i < fib (k+1) →
    (row k)[i]? = some (flipWord (fib (k+2)+i))
  | 0, i, hi => by
    have : i = 0 := by simpa using hi
    subst i
    change some [] = some ((digits348366 1).reverse.map Bool.not)
    simp [digitsOne]
  | 1, i, hi => by
    have : i = 0 := by simpa using hi
    subst i
    have h := step 2 1 (by decide) (by decide) (by decide)
    change some [false] = some (flipWord 2)
    rw [h]
    change some [false] = some (false :: (digits348366 1).reverse.map Bool.not)
    simp [digitsOne]
  | k+2, i, hi => by
    have h3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
    have h4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
    have pos1 : 0 < fib (k+1) := fib_pos.mpr (by omega)
    have pos2 : 0 < fib (k+2) := fib_pos.mpr (by omega)
    have cur := genAt (k+2) i hi
    change generation (fib (k+4)+i) = k+3 at cur
    change i < fib (k+3) at hi
    rw [splitRow]
    by_cases left : i < fib (k+1)
    · have prev := genAt k i left
      have e := step (fib (k+4)+i) (fib (k+2)+i) (by omega) (by omega) (by rw [cur]; omega)
      rw [List.getElem?_append_left (by simpa [rowSize] using left),
        List.getElem?_map, entry k i left, e]
      simp [cur, prev]
    · let j := i - fib (k+1)
      have hj : j < fib (k+2) := by dsimp [j]; omega
      have prev := genAt (k+1) j hj
      change generation (fib (k+3)+j) = k+2 at prev
      have e := step (fib (k+4)+i) (fib (k+3)+j) (by omega)
        (by dsimp [j]; omega) (by rw [cur]; dsimp [j]; omega)
      rw [List.getElem?_append_right (by simp [rowSize]; omega), List.length_map, rowSize,
        List.getElem?_map, entry (k+1) j hj, e]
      simp [cur, prev]

end TreeProof

theorem OMA.solution : type_of% @OMA.S_oeis_a232559.main := by
  intro n hn
  have h : 2 ≤ greatestFib n := le_greatestFib.mpr (by change 1 ≤ n; omega)
  let k := greatestFib n - 2
  have eqk : greatestFib n = k+2 := by dsimp [k]; omega
  have hg : generation n = k+1 := by unfold generation; omega
  have lo := fib_greatestFib_le n
  have hi := lt_fib_greatestFib_add_one n
  rw [eqk] at lo hi
  rw [show fib (k+2+1) = fib (k+1)+fib (k+2) from fib_add_two] at hi
  have he := TreeProof.entry k (n - fib (k+2)) (by omega)
  rw [show fib (k+2)+(n - fib (k+2)) = n by omega] at he
  simpa [hg] using he
