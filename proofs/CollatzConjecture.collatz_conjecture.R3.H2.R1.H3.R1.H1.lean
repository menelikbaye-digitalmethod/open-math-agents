import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1

/-!
# Collatz predecessor count

The original proof by @Twalways uses a binary tree of odd predecessors that
are coprime to 3. The two exponents for each parent can be chosen directly
from its residue modulo 18. The odd part of `3*m+1` recovers the parent
from any selected predecessor `m`.

See R. E. Crandall, On the 3x+1 problem, Math. Comp. 32 (1978), 1281–1292.
-/

open CollatzConjecture

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

private lemma oddPart_of_odd {x : ℕ} (hx : x % 2 = 1) : oddPart x = x := by
  cases x with
  | zero => omega
  | succ k =>
    unfold oddPart
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma oddPart_two_mul {m : ℕ} (hm : 0 < m) : oddPart (2 * m) = oddPart m := by
  cases h : 2 * m with
  | zero => omega
  | succ k =>
    conv_lhs => unfold oddPart
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]

private lemma oddPart_two_pow_mul : ∀ k x : ℕ, x % 2 = 1 → oddPart (2 ^ k * x) = x
  | 0, x, hx => by simpa using oddPart_of_odd hx
  | k + 1, x, hx => by
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) (by omega)
    rw [pow_succ', mul_assoc, oddPart_two_mul hpos]
    exact oddPart_two_pow_mul k x hx

private lemma collatz_even_pow : ∀ e x : ℕ, collatzStep^[e] (2 ^ e * x) = x
  | 0, x => by simp
  | e + 1, x => by
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (e + 1) * x) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have hstep : collatzStep (2 ^ (e + 1) * x) = 2 ^ e * x := by
      simp only [collatzStep, if_pos he]
      rw [pow_succ', mul_assoc]
      omega
    rw [hstep]
    exact collatz_even_pow e x

private lemma collatz_odd_reach {c x e : ℕ} (hc : c % 2 = 1) (h3 : 3 * c + 1 = 2 ^ e * x) :
    ∃ t : ℕ, collatzStep^[t] c = x := by
  refine ⟨e + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have ho : ¬ Even c := by rw [Nat.even_iff]; omega
  have hstep : collatzStep c = 2 ^ e * x := by
    simp only [collatzStep, if_neg ho, h3]
  rw [hstep]
  exact collatz_even_pow e x

/-- For a parent that is odd and coprime to 3, select two inverse
steps of the form `m = (2^e * x - 1) / 3`. -/
private def childExponents (x : ℕ) : ℕ × ℕ :=
  match x % 18 with
  | 1 => (2, 4)
  | 5 => (3, 5)
  | 7 => (4, 6)
  | 11 => (1, 3)
  | 13 => (2, 6)
  | 17 => (1, 5)
  | _ => (0, 0)

private def childPair (x : ℕ) : ℕ × ℕ :=
  let e := childExponents x
  ((2 ^ e.1 * x - 1) / 3, (2 ^ e.2 * x - 1) / 3)

set_option maxHeartbeats 1500000 in
private lemma childPair_arithmetic {x : ℕ} (hodd : x % 2 = 1) (h3 : ¬ 3 ∣ x) :
    let e := childExponents x
    let p := childPair x
    p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ ¬ 3 ∣ p.1 ∧ ¬ 3 ∣ p.2 ∧
      p.1 < p.2 ∧ p.2 < 64 * x ∧
      3 * p.1 + 1 = 2 ^ e.1 * x ∧ 3 * p.2 + 1 = 2 ^ e.2 * x := by
  have residues : x % 18 = 1 ∨ x % 18 = 5 ∨ x % 18 = 7 ∨
      x % 18 = 11 ∨ x % 18 = 13 ∨ x % 18 = 17 := by omega
  rcases residues with hr | hr | hr | hr | hr | hr <;>
    norm_num [childPair, childExponents, hr] <;> omega

private lemma childPair_spec {x : ℕ} (hodd : x % 2 = 1) (h3 : ¬ 3 ∣ x) :
    let p := childPair x
    p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ ¬ 3 ∣ p.1 ∧ ¬ 3 ∣ p.2 ∧
    p.1 < p.2 ∧ p.2 < 64 * x ∧
    oddPart (3 * p.1 + 1) = x ∧ oddPart (3 * p.2 + 1) = x ∧
    (∃ t : ℕ, collatzStep^[t] p.1 = x) ∧ (∃ t : ℕ, collatzStep^[t] p.2 = x) := by
  have arithmetic := childPair_arithmetic hodd h3
  dsimp only at arithmetic ⊢
  obtain ⟨hu, hv, hu3, hv3, huv, hv64, he₁, he₂⟩ := arithmetic
  refine ⟨hu, hv, hu3, hv3, huv, hv64, ?_, ?_, collatz_odd_reach hu he₁,
    collatz_odd_reach hv he₂⟩
  · rw [he₁]
    exact oddPart_two_pow_mul _ _ hodd
  · rw [he₂]
    exact oddPart_two_pow_mul _ _ hodd

private def treeNode (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => b
  | L + 1, w =>
      let p := childPair (treeNode b L (w / 2))
      if w % 2 = 0 then p.1 else p.2

private lemma treeNode_props (b : ℕ) (hb5 : b % 6 = 5) :
    ∀ L w : ℕ,
      treeNode b L w % 2 = 1 ∧
      ¬ 3 ∣ treeNode b L w ∧
      treeNode b L w ≤ 64 ^ L * b ∧
      ∃ t : ℕ, collatzStep^[t] (treeNode b L w) = b
  | 0, _ => by
      simp only [treeNode, pow_zero, one_mul]
      exact ⟨by omega, by omega, le_rfl, 0, rfl⟩
  | L + 1, w => by
      obtain ⟨hodd, h3, hle, t1, ht1⟩ := treeNode_props b hb5 L (w / 2)
      have hspec := childPair_spec hodd h3
      dsimp only at hspec
      obtain ⟨hu_odd, hv_odd, hu3, hv3, huv, hv64, _, _, hru, hrv⟩ := hspec
      simp only [treeNode]
      by_cases hw : w % 2 = 0
      · simp only [if_pos hw]
        obtain ⟨t2, ht2⟩ := hru
        refine ⟨hu_odd, hu3, ?_, t1 + t2, ?_⟩
        · calc (childPair (treeNode b L (w / 2))).1
              ≤ 64 * treeNode b L (w / 2) := by omega
            _ ≤ 64 * (64 ^ L * b) := Nat.mul_le_mul_left 64 hle
            _ = 64 ^ (L + 1) * b := by rw [pow_succ', mul_assoc]
        · rw [Function.iterate_add_apply, ht2, ht1]
      · simp only [if_neg hw]
        obtain ⟨t2, ht2⟩ := hrv
        refine ⟨hv_odd, hv3, ?_, t1 + t2, ?_⟩
        · calc (childPair (treeNode b L (w / 2))).2
              ≤ 64 * treeNode b L (w / 2) := by omega
            _ ≤ 64 * (64 ^ L * b) := Nat.mul_le_mul_left 64 hle
            _ = 64 ^ (L + 1) * b := by rw [pow_succ', mul_assoc]
        · rw [Function.iterate_add_apply, ht2, ht1]

private lemma treeNode_inj (b : ℕ) (hb5 : b % 6 = 5) :
    ∀ L w1 w2 : ℕ, w1 < 2 ^ L → w2 < 2 ^ L →
      treeNode b L w1 = treeNode b L w2 → w1 = w2
  | 0, w1, w2, h1, h2, _ => by simp at h1 h2; omega
  | L + 1, w1, w2, h1, h2, heq => by
      obtain ⟨hodd1, h31, _, _⟩ := treeNode_props b hb5 L (w1 / 2)
      obtain ⟨hodd2, h32, _, _⟩ := treeNode_props b hb5 L (w2 / 2)
      have hs1 := childPair_spec hodd1 h31
      have hs2 := childPair_spec hodd2 h32
      dsimp only at hs1 hs2
      have hparent1 : oddPart (3 * treeNode b (L + 1) w1 + 1) = treeNode b L (w1 / 2) := by
        simp only [treeNode]
        split_ifs
        · exact hs1.2.2.2.2.2.2.1
        · exact hs1.2.2.2.2.2.2.2.1
      have hparent2 : oddPart (3 * treeNode b (L + 1) w2 + 1) = treeNode b L (w2 / 2) := by
        simp only [treeNode]
        split_ifs
        · exact hs2.2.2.2.2.2.2.1
        · exact hs2.2.2.2.2.2.2.2.1
      have hparent_eq : treeNode b L (w1 / 2) = treeNode b L (w2 / 2) := by
        rw [← hparent1, ← hparent2, heq]
      have hdiv1 : w1 / 2 < 2 ^ L := by rw [pow_succ'] at h1; omega
      have hdiv2 : w2 / 2 < 2 ^ L := by rw [pow_succ'] at h2; omega
      have hdiv_eq : w1 / 2 = w2 / 2 := treeNode_inj b hb5 L (w1 / 2) (w2 / 2) hdiv1 hdiv2 hparent_eq
      have hlt_uv : (childPair (treeNode b L (w1 / 2))).1 < (childPair (treeNode b L (w1 / 2))).2 :=
        hs1.2.2.2.2.1
      simp only [treeNode, hdiv_eq] at heq
      have hmod_eq : w1 % 2 = w2 % 2 := by
        by_cases hw1 : w1 % 2 = 0 <;> by_cases hw2 : w2 % 2 = 0
        · omega
        · simp only [if_pos hw1, if_neg hw2] at heq
          rw [hdiv_eq] at hlt_uv
          omega
        · simp only [if_neg hw1, if_pos hw2] at heq
          rw [hdiv_eq] at hlt_uv
          omega
        · omega
      omega

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1.H1 := by
  classical
  intro b L hb5
  let Target := (Finset.range (64 ^ L * b + 1)).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)
  have hsub : (Finset.range (2 ^ L)).image (treeNode b L) ⊆ Target := by
    intro m hm
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hodd, h3, hle, hreach⟩ := treeNode_props b hb5 L w
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd, h3, hreach⟩
  have hcard_img : ((Finset.range (2 ^ L)).image (treeNode b L)).card = 2 ^ L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro w1 hw1 w2 hw2 heq
    exact treeNode_inj b hb5 L w1 w2 (Finset.mem_range.mp hw1) (Finset.mem_range.mp hw2) heq
  have hle : 2 ^ L ≤ Target.card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  exact hle
