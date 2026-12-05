import OMAStatements.S_oeis_a288520

namespace OMA_A288520_Proof

open OMA.S_oeis_a288520

private inductive Block where
  | A
  | B
  | C

private def blockWord : Block → List Bool
  | .A => [false, true, false]
  | .B => [false, false, true, false]
  | .C => [true, false]

private def decode (bs : List Block) : List Bool :=
  bs.flatMap blockWord ++ [true]

private def stepBlock : Block → List Block
  | .A => [.B]
  | .B => [.A, .C, .C]
  | .C => [.A]

private def step (bs : List Block) : List Block :=
  bs.flatMap stepBlock

private lemma scan_A (w : List Bool) :
    scan (false :: true :: false :: w) = false :: false :: true :: false :: scan w := by
  simp [scan]

private lemma scan_B (w : List Bool) :
    scan (false :: false :: true :: false :: w) =
      false :: true :: false :: true :: false :: true :: false :: scan w := by
  simp [scan]

private lemma scan_C (w : List Bool) :
    scan (true :: false :: w) = false :: true :: false :: scan w := by
  simp [scan]

private lemma scan_decode : ∀ bs : List Block, scan (decode bs) = decode (step bs)
  | [] => by simp [decode, step, scan]
  | .A :: bs => by
      have ih := scan_decode bs
      simpa [decode, step, stepBlock, blockWord, scan_A] using ih
  | .B :: bs => by
      have ih := scan_decode bs
      simpa [decode, step, stepBlock, blockWord, scan_B] using ih
  | .C :: bs => by
      have ih := scan_decode bs
      simpa [decode, step, stepBlock, blockWord, scan_C] using ih

private def blocks : ℕ → List Block
  | 0 => [.A]
  | n + 1 => step (blocks n)

private lemma word_succ : ∀ n : ℕ, word (n + 1) = decode (blocks n)
  | 0 => by simp [word, decode, blocks, blockWord, scan]
  | n + 1 => by
      rw [word, word_succ n, scan_decode, blocks]

private def len0 (bs : List Block) : ℕ :=
  (bs.flatMap blockWord).length

private lemma decode_length (bs : List Block) :
    (decode bs).length = len0 bs + 1 := by
  simp [decode, len0]

private lemma len0_append (bs₁ bs₂ : List Block) :
    len0 (bs₁ ++ bs₂) = len0 bs₁ + len0 bs₂ := by
  simp [len0, List.flatMap_append]

private lemma step_append (bs₁ bs₂ : List Block) :
    step (bs₁ ++ bs₂) = step bs₁ ++ step bs₂ := by
  simp [step, List.flatMap_append]

private lemma len0_step3_block (b : Block) :
    len0 (step (step (stepBlock b))) = len0 (stepBlock b) + 2 * len0 [b] := by
  cases b <;> rfl

private lemma len0_step3 :
    ∀ bs : List Block, len0 (step (step (step bs))) = len0 (step bs) + 2 * len0 bs
  | [] => rfl
  | b :: bs => by
      have ih := len0_step3 bs
      have hb := len0_step3_block b
      have h1 : step (b :: bs) = stepBlock b ++ step bs := by
        simp [step]
      have h2 : step (step (b :: bs)) = step (stepBlock b) ++ step (step bs) := by
        rw [h1, step_append]
      have h3 : step (step (step (b :: bs))) =
          step (step (stepBlock b)) ++ step (step (step bs)) := by
        rw [h2, step_append]
      have hl : len0 (b :: bs) = len0 [b] + len0 bs := by
        simp [len0]
      rw [h3, h1, len0_append, len0_append, hl]
      omega

private lemma word_step3 (n : ℕ) :
    (word (n + 4)).length + 2 = (word (n + 2)).length + 2 * (word (n + 1)).length := by
  rw [word_succ (n + 3), word_succ (n + 1), word_succ n]
  simp only [decode_length, blocks]
  have h := len0_step3 (blocks n)
  omega

private lemma len_eq_a288523 : ∀ n : ℕ, (word n).length = a288523 n
  | 0 => rfl
  | 1 => by simp [word, scan, a288523]
  | 2 => by simp [word, scan, a288523]
  | 3 => by simp [word, scan, a288523]
  | 4 => by simp [word, scan, a288523]
  | n + 5 => by
      have h4 := len_eq_a288523 (n + 4)
      have h3 := len_eq_a288523 (n + 3)
      have h2 := len_eq_a288523 (n + 2)
      have h1 := len_eq_a288523 (n + 1)
      have s0 := word_step3 n
      have s1 : (word (n + 5)).length + 2 =
          (word (n + 3)).length + 2 * (word (n + 2)).length := word_step3 (n + 1)
      simp only [a288523]
      omega

end OMA_A288520_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a288520.main := by
  intro n
  exact OMA_A288520_Proof.len_eq_a288523 n
