import OMAStatements.S_oeis_a390626
import Mathlib

/- Proof outline. Write n = 2^m * q with q odd. The divisors of n are the numbers
2^j * d with j at most m and d an odd divisor of q. The blocks of all divisors of n
(cut where the next divisor exceeds twice its predecessor) are the unions of these
towers over the blocks of the odd divisors of q, cut where the next odd divisor
exceeds 2^(m+1) times its predecessor. Each such block sums to (2^(m+1) - 1) times
its odd block sum, and d to q / d reverses the odd blocks, so the part list of n is
the list of (2^(m+1) - 1) * W(B) over the odd blocks B, where W(B) is the average of
the sum of B and the sum of q / d over B. Equal part counts at k and 2k force equal
odd blocks for the thresholds 2^(m+1) and 2^(m+2), and the factor is
(2^(m+2) - 1) / (2^(m+1) - 1). -/

namespace OMA.S_oeis_a390626

universe u

/- Equal block counts for nested cut rules force equal blocks. -/

private theorem assemble_count {α : Type u} (cut : α → α → Bool) (a : α) (rest : List α) :
    (assemble a rest (tailBoundaries cut a rest)).2.length =
      (tailBoundaries cut a rest).countP id := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    cases hcut : cut a b with
    | false => simpa [assemble, tailBoundaries, hcut, List.countP_cons] using ih b
    | true => simpa [assemble, tailBoundaries, hcut, List.countP_cons] using ih b

private theorem blocks_length_cons {α : Type u} (cut : α → α → Bool)
    (a : α) (rest : List α) :
    (blocks cut (a :: rest)).length = (boundaries cut (a :: rest)).countP id + 1 := by
  exact congrArg (· + 1) (assemble_count cut a rest)

private theorem compare_tail_boundaries {α : Type u} (p q : α → α → Bool)
    (hweak : ∀ a b, q a b = true → p a b = true) (a : α) (rest : List α) :
    let ps := tailBoundaries p a rest
    let qs := tailBoundaries q a rest
    qs.countP id ≤ ps.countP id ∧ (ps.countP id = qs.countP id → ps = qs) := by
  induction rest generalizing a with
  | nil => simp [tailBoundaries]
  | cons b rest ih =>
    have hle := (ih b).1
    have heq := (ih b).2
    cases hq : q a b with
    | false =>
      cases hp : p a b with
      | false => simpa [tailBoundaries, List.countP_cons, hp, hq] using ih b
      | true =>
        have hlt := Nat.lt_succ_of_le hle
        constructor
        · simpa [tailBoundaries, List.countP_cons, hp, hq] using Nat.le_of_lt hlt
        · intro hcount
          have htail : (tailBoundaries p b rest).countP id + 1 =
              (tailBoundaries q b rest).countP id := by
            simpa [tailBoundaries, List.countP_cons, hp, hq] using hcount
          exact (Nat.ne_of_lt hlt htail.symm).elim
    | true =>
      have hp := hweak a b hq
      constructor
      · simpa [tailBoundaries, List.countP_cons, hp, hq] using Nat.add_le_add_right hle 1
      · intro hcount
        have hshift : (tailBoundaries p b rest).countP id + 1 =
            (tailBoundaries q b rest).countP id + 1 := by
          simpa [tailBoundaries, List.countP_cons, hp, hq] using hcount
        simpa [tailBoundaries, hp, hq] using
          congrArg (List.cons true) (heq (Nat.add_right_cancel hshift))

private theorem boundaries_eq_of_block_count_eq {α : Type u} (p q : α → α → Bool)
    (hweak : ∀ a b, q a b = true → p a b = true) (xs : List α)
    (hcount : (blocks p xs).length = (blocks q xs).length) :
    boundaries p xs = boundaries q xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    rw [blocks_length_cons, blocks_length_cons] at hcount
    exact (compare_tail_boundaries p q hweak a rest).2 (Nat.add_right_cancel hcount)

private theorem blocks_eq_of_block_count_eq {α : Type u} (p q : α → α → Bool)
    (hweak : ∀ a b, q a b = true → p a b = true) (xs : List α)
    (hcount : (blocks p xs).length = (blocks q xs).length) :
    blocks p xs = blocks q xs := by
  have hb := boundaries_eq_of_block_count_eq p q hweak xs hcount
  cases xs with
  | nil => rfl
  | cons a rest => simp only [blocks, hb]

private theorem ratioCut_weakens {T T' : ℕ} (hle : T ≤ T') (d e : ℕ) :
    ratioCut T' d e = true → ratioCut T d e = true := by
  simp only [ratioCut, decide_eq_true_eq]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d hle)

private theorem groupByThreshold_eq_of_length_eq {T T' : ℕ} (hle : T ≤ T')
    (ds : List ℕ)
    (hcount : (groupByThreshold T ds).length = (groupByThreshold T' ds).length) :
    groupByThreshold T ds = groupByThreshold T' ds :=
  blocks_eq_of_block_count_eq _ _ (ratioCut_weakens hle) ds hcount

/- General facts about `blocks`. -/

section Blocks

variable {α : Type u}

/-- No cut between adjacent entries. -/
def NoCut (cut : α → α → Bool) (L : List α) : Prop :=
  L.IsChain (fun a b => cut a b = false)

/-- Every entry of a block is cut from every entry of the next block. -/
def Junctions (cut : α → α → Bool) (Ls : List (List α)) : Prop :=
  Ls.IsChain (fun L L' => ∀ x ∈ L, ∀ y ∈ L', cut x y = true)

theorem blocks_singleton (cut : α → α → Bool) (a : α) : blocks cut [a] = [[a]] := rfl

theorem blocks_cons_cons (cut : α → α → Bool) (a b : α) (rest : List α) :
    ∃ H Tl, blocks cut (b :: rest) = H :: Tl ∧
      blocks cut (a :: b :: rest) = if cut a b = true then [a] :: H :: Tl else (a :: H) :: Tl := by
  refine ⟨(assemble b rest (tailBoundaries cut b rest)).1,
    (assemble b rest (tailBoundaries cut b rest)).2, rfl, ?_⟩
  cases h : cut a b <;> simp [blocks, boundaries, tailBoundaries, assemble, h]

theorem blocks_of_noCut (cut : α → α → Bool) :
    ∀ L : List α, L ≠ [] → NoCut cut L → blocks cut L = [L]
  | [], h, _ => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: rest, _, h => by
    obtain ⟨H, Tl, hb, hab⟩ := blocks_cons_cons cut a b rest
    unfold NoCut at h
    rw [List.isChain_cons_cons] at h
    have ih := blocks_of_noCut cut (b :: rest) (List.cons_ne_nil _ _) h.2
    rw [hb] at ih
    obtain ⟨rfl, rfl⟩ := List.cons.inj ih
    rw [hab, h.1]
    simp

theorem blocks_append (cut : α → α → Bool) :
    ∀ (L : List α) (b : α) (M : List α), L ≠ [] → (∀ x ∈ L, cut x b = true) →
      blocks cut (L ++ b :: M) = blocks cut L ++ blocks cut (b :: M)
  | [], _, _, h, _ => absurd rfl h
  | [a], b, M, _, hc => by
    obtain ⟨H, Tl, hb, hab⟩ := blocks_cons_cons cut a b M
    show blocks cut (a :: b :: M) = blocks cut [a] ++ blocks cut (b :: M)
    rw [hab, hb, hc a (List.mem_singleton_self a), blocks_singleton]
    simp
  | a :: a' :: L, b, M, _, hc => by
    obtain ⟨H, Tl, hb, hab⟩ := blocks_cons_cons cut a a' (L ++ b :: M)
    obtain ⟨H', Tl', hb', hab'⟩ := blocks_cons_cons cut a a' L
    have ih := blocks_append cut (a' :: L) b M (List.cons_ne_nil _ _)
      (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    have e : a' :: L ++ b :: M = a' :: (L ++ b :: M) := rfl
    rw [e, hb, hb', List.cons_append] at ih
    obtain ⟨rfl, rfl⟩ := List.cons.inj ih
    show blocks cut (a :: a' :: (L ++ b :: M)) = blocks cut (a :: a' :: L) ++ blocks cut (b :: M)
    rw [hab, hab']
    by_cases h : cut a a' = true <;> simp [h]

theorem blocks_flatten_eq (cut : α → α → Bool) : ∀ Ls : List (List α),
    (∀ L ∈ Ls, L ≠ [] ∧ NoCut cut L) → Junctions cut Ls → blocks cut Ls.flatten = Ls
  | [], _, _ => rfl
  | [L], h, _ => by
    show blocks cut (L ++ []) = [L]
    rw [List.append_nil]
    exact blocks_of_noCut cut L (h L (by simp)).1 (h L (by simp)).2
  | L :: L' :: Ls, h, hj => by
    unfold Junctions at hj
    rw [List.isChain_cons_cons] at hj
    have ih := blocks_flatten_eq cut (L' :: Ls)
      (fun B hB => h B (List.mem_cons_of_mem _ hB)) hj.2
    obtain ⟨b, M, hbM⟩ := List.exists_cons_of_ne_nil (h L' (by simp)).1
    subst hbM
    have hL := h L (by simp)
    have e1 : (L :: (b :: M) :: Ls).flatten = L ++ b :: (M ++ Ls.flatten) := by simp
    have e2 : ((b :: M) :: Ls).flatten = b :: (M ++ Ls.flatten) := by simp
    rw [e1, blocks_append cut L b _ hL.1 (fun x hx => hj.1 x hx b (by simp)), ← e2, ih,
      blocks_of_noCut cut L hL.1 hL.2, List.singleton_append]

theorem blocks_spec (cut : α → α → Bool) : ∀ xs : List α,
    (blocks cut xs).flatten = xs ∧ ∀ B ∈ blocks cut xs, B ≠ [] ∧ NoCut cut B
  | [] => by simp [blocks]
  | [a] => by
    rw [blocks_singleton]
    refine ⟨by simp, ?_⟩
    intro B hB
    rw [List.mem_singleton] at hB
    subst hB
    exact ⟨List.cons_ne_nil _ _, List.IsChain.singleton _⟩
  | a :: b :: rest => by
    obtain ⟨H, Tl, hb, hab⟩ := blocks_cons_cons cut a b rest
    obtain ⟨hf, hB⟩ := blocks_spec cut (b :: rest)
    rw [hb] at hf hB
    obtain ⟨hHne, hHnc⟩ := hB H (by simp)
    obtain ⟨h0, H', hH⟩ := List.exists_cons_of_ne_nil hHne
    rw [hH] at hf
    have hf' : h0 :: (H' ++ Tl.flatten) = b :: rest := by simpa using hf
    have hb0 : h0 = b := (List.cons.inj hf').1
    have hrest : H' ++ Tl.flatten = rest := (List.cons.inj hf').2
    rw [hb0] at hH
    subst hH
    rw [hab]
    by_cases hc : cut a b = true
    · rw [if_pos hc]
      refine ⟨by simp [hrest], ?_⟩
      intro B hB'
      simp only [List.mem_cons] at hB'
      rcases hB' with rfl | rfl | hB'
      · exact ⟨List.cons_ne_nil _ _, List.IsChain.singleton _⟩
      · exact ⟨hHne, hHnc⟩
      · exact hB B (List.mem_cons_of_mem _ hB')
    · rw [if_neg hc]
      refine ⟨by simp [hrest], ?_⟩
      intro B hB'
      simp only [List.mem_cons] at hB'
      rcases hB' with rfl | hB'
      · refine ⟨List.cons_ne_nil _ _, ?_⟩
        unfold NoCut at hHnc ⊢
        rw [List.isChain_cons_cons]
        exact ⟨by simpa using hc, hHnc⟩
      · exact hB B (List.mem_cons_of_mem _ hB')

theorem junctions_of_pairwise (cut : α → α → Bool) : ∀ Ls : List (List α),
    Ls.Pairwise (fun L L' => ∀ x ∈ L, ∀ y ∈ L', cut x y = true) → Junctions cut Ls
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | L :: L' :: Ls, h => by
    unfold Junctions
    rw [List.isChain_cons_cons]
    exact ⟨(List.pairwise_cons.1 h).1 L' (by simp), junctions_of_pairwise cut (L' :: Ls) h.of_cons⟩

end Blocks

/- Blocks of an increasing list under a ratio cut. -/

theorem blocks_pairwise (T : ℕ) : ∀ xs : List ℕ, xs.Pairwise (· < ·) →
    (blocks (ratioCut T) xs).Pairwise (fun B B' => ∀ d ∈ B, ∀ e ∈ B', T * d < e)
  | [], _ => by simp [blocks]
  | [a], _ => by simp [blocks_singleton]
  | a :: b :: rest, hs => by
    obtain ⟨H, Tl, hb, hab⟩ := blocks_cons_cons (ratioCut T) a b rest
    have hs' := hs.of_cons
    have ih := blocks_pairwise T (b :: rest) hs'
    obtain ⟨hf, hB⟩ := blocks_spec (ratioCut T) (b :: rest)
    rw [hb] at ih hf hB
    obtain ⟨h0, H', hH⟩ := List.exists_cons_of_ne_nil (hB H (by simp)).1
    rw [hH] at hf
    have hf' : h0 :: (H' ++ Tl.flatten) = b :: rest := by simpa using hf
    have hb0 : h0 = b := (List.cons.inj hf').1
    have hrest : H' ++ Tl.flatten = rest := (List.cons.inj hf').2
    rw [hb0] at hH
    subst hH
    have hlt : ∀ y ∈ b :: rest, a < y := fun y hy => (List.pairwise_cons.1 hs).1 y hy
    have memTl : ∀ B ∈ Tl, ∀ y ∈ B, y ∈ rest := by
      intro B hB y hy
      rw [← hrest]
      exact List.mem_append_right _ (List.mem_flatten.2 ⟨B, hB, hy⟩)
    have memH : ∀ y ∈ H', y ∈ rest := fun y hy => by
      rw [← hrest]
      exact List.mem_append_left _ hy
    have hmin : ∀ y ∈ rest, b < y := (List.pairwise_cons.1 hs').1
    rw [List.pairwise_cons] at ih
    rw [hab]
    by_cases hc : ratioCut T a b = true
    · rw [if_pos hc]
      have hTa : T * a < b := by simpa [ratioCut] using hc
      refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ih⟩
      intro B' hB' d hd e he
      rw [List.mem_singleton] at hd
      rw [hd]
      simp only [List.mem_cons] at hB'
      rcases hB' with hB' | hB'
      · rw [hB'] at he
        rcases List.mem_cons.1 he with he' | he'
        · rw [he']
          exact hTa
        · have := hmin e (memH e he')
          omega
      · have := hmin e (memTl B' hB' e he)
        omega
    · rw [if_neg hc]
      refine List.pairwise_cons.2 ⟨?_, ih.2⟩
      intro B' hB' d hd e he
      have hTh : T * b < e := ih.1 B' hB' b (by simp) e he
      rcases List.mem_cons.1 hd with hd' | hd'
      · rw [hd']
        have : T * a ≤ T * b :=
          Nat.mul_le_mul (le_refl T) (Nat.le_of_lt (hlt b (by simp)))
        omega
      · exact ih.1 B' hB' d hd' e he

/-- Two increasing lists with the same members are equal. -/
theorem pairwise_lt_eq : ∀ (l1 l2 : List ℕ), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
    (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).1 (by simp)
  | a :: t1, b :: t2, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha : a ∈ b :: t2 := (h a).1 (by simp)
      have hb : b ∈ a :: t1 := (h b).2 (by simp)
      rcases List.mem_cons.1 ha with ha | ha
      · exact ha
      rcases List.mem_cons.1 hb with hb | hb
      · exact hb.symm
      have := h2.1 a ha
      have := h1.1 b hb
      omega
    subst hab
    have e : t1 = t2 := pairwise_lt_eq t1 t2 h1.2 h2.2 (fun x => by
      constructor
      · intro hx
        have hlt := h1.1 x hx
        rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
        · omega
        · exact e
      · intro hx
        have hlt := h2.1 x hx
        rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
        · omega
        · exact e)
    rw [e]

theorem noCut_of_gap : ∀ L : List ℕ, L.Pairwise (· < ·) →
    (∀ x ∈ L, ∀ y ∈ L, x < y → ∃ z ∈ L, x < z ∧ z ≤ 2 * x) → NoCut (ratioCut 2) L
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: rest, hs, h => by
    unfold NoCut
    rw [List.isChain_cons_cons]
    have hab : a < b := (List.pairwise_cons.1 hs).1 b (by simp)
    have hbr : ∀ w ∈ rest, b < w := (List.pairwise_cons.1 hs.of_cons).1
    refine ⟨?_, noCut_of_gap (b :: rest) hs.of_cons ?_⟩
    · obtain ⟨z, hz, h1, h2⟩ := h a (by simp) b (by simp) hab
      have hbz : b ≤ z := by
        rcases List.mem_cons.1 hz with hz | hz
        · omega
        rcases List.mem_cons.1 hz with hz | hz
        · omega
        · have := hbr z hz
          omega
      simp only [ratioCut, decide_eq_false_iff_not]
      omega
    · intro x hx y hy hxy
      obtain ⟨z, hz, h1, h2⟩ :=
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
      refine ⟨z, ?_, h1, h2⟩
      rcases List.mem_cons.1 hz with hz | hz
      · exfalso
        have : b ≤ x := by
          rcases List.mem_cons.1 hx with hx | hx
          · omega
          · have := hbr x hx
            omega
        omega
      · exact hz

theorem succ_of_noCut {cut : ℕ → ℕ → Bool} : ∀ L : List ℕ, L.Pairwise (· < ·) → NoCut cut L →
    ∀ x ∈ L, ∀ y ∈ L, x < y → ∃ z ∈ L, x < z ∧ cut x z = false
  | [], _, _, x, hx, _, _, _ => absurd hx (by simp)
  | [a], _, _, x, hx, y, hy, hxy => by
    simp only [List.mem_singleton] at hx hy
    omega
  | a :: b :: rest, hs, hnc, x, hx, y, hy, hxy => by
    unfold NoCut at hnc
    rw [List.isChain_cons_cons] at hnc
    rcases List.mem_cons.1 hx with hx | hx'
    · subst hx
      exact ⟨b, by simp, (List.pairwise_cons.1 hs).1 b (by simp), hnc.1⟩
    · have hy' : y ∈ b :: rest := by
        rcases List.mem_cons.1 hy with hy | hy'
        · exfalso
          have := (List.pairwise_cons.1 hs).1 x hx'
          omega
        · exact hy'
      obtain ⟨z, hz, h1, h2⟩ := succ_of_noCut (b :: rest) hs.of_cons hnc.2 x hx' y hy' hxy
      exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩

/- Divisors. -/

theorem mem_divisors {n x : ℕ} (hn : 0 < n) : x ∈ divisors n ↔ 0 < x ∧ x ∣ n := by
  unfold divisors
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2), h⟩

theorem divisors_sorted (n : ℕ) : (divisors n).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem two_pow_mul_odd_inj {j l d e : ℕ} (hd : Odd d) (he : Odd e)
    (h : 2 ^ j * d = 2 ^ l * e) : j = l ∧ d = e := by
  have key : ∀ {j l d e : ℕ}, Odd d → j < l → 2 ^ j * d ≠ 2 ^ l * e := by
    intro j l d e hd hjl h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hjl
    have h2 : 2 ^ j * d = 2 ^ j * (2 * (2 ^ t * e)) := by rw [h]; ring
    have h3 : d = 2 * (2 ^ t * e) := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) h2
    exact (Nat.not_even_iff_odd.2 hd) ⟨2 ^ t * e, by rw [h3]; ring⟩
  rcases Nat.lt_trichotomy j l with hjl | rfl | hjl
  · exact absurd h (key hd hjl)
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) h⟩
  · exact absurd h.symm (key he hjl)

theorem dvd_two_pow_mul {m q x : ℕ} (hx : x ∣ 2 ^ m * q) :
    ∃ j ≤ m, ∃ e, e ∣ q ∧ x = 2 ^ j * e := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hx
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
  exact ⟨j, hj, z, hz, rfl⟩

theorem tower_hit (e x : ℕ) : ∀ m : ℕ, e ≤ 2 * x → x < 2 ^ m * e →
    ∃ i ≤ m, x < 2 ^ i * e ∧ 2 ^ i * e ≤ 2 * x
  | 0, h1, h2 => ⟨0, le_refl 0, by simpa using h2, by simpa using h1⟩
  | m + 1, h1, h2 => by
    by_cases h : x < 2 ^ m * e
    · obtain ⟨i, hi, h3, h4⟩ := tower_hit e x m h1 h
      exact ⟨i, by omega, h3, h4⟩
    · refine ⟨m + 1, le_refl _, h2, ?_⟩
      have h5 : 2 ^ (m + 1) * e = 2 * (2 ^ m * e) := by rw [pow_succ]; ring
      omega

theorem quot_lt_quot_of_dvd {q a b : ℕ} (hq : 0 < q) (ha : a ∣ q) (hb : b ∣ q) (ha0 : 0 < a)
    (hab : a < b) : q / b < q / a := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have hb0 : 0 < b := by omega
  have eA : q / a = A := by rw [hA, Nat.mul_div_cancel_left A ha0]
  have eB : q / b = B := by rw [hB, Nat.mul_div_cancel_left B hb0]
  rw [eA, eB]
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      omega
    · exact h
  by_contra hcon
  have hcon' : A ≤ B := by omega
  have h1 : a * A < b * A := mul_lt_mul_of_pos_right hab hA0
  have h2 : b * A ≤ b * B := Nat.mul_le_mul (le_refl b) hcon'
  omega

theorem cut_flip {q T a b : ℕ} (hq : 0 < q) (ha : a ∣ q) (hb : b ∣ q) (ha0 : 0 < a)
    (hb0 : 0 < b) : T * (q / b) < q / a ↔ T * a < b := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have eA : q / a = A := by rw [hA, Nat.mul_div_cancel_left A ha0]
  have eB : q / b = B := by rw [hB, Nat.mul_div_cancel_left B hb0]
  rw [eA, eB]
  have key : (a * b) * (T * B) = q * (T * a) := by rw [hB]; ring
  have key2 : (a * b) * A = q * b := by rw [hA]; ring
  rw [← Nat.mul_lt_mul_left (Nat.mul_pos ha0 hb0), key, key2, Nat.mul_lt_mul_left hq]

/- Towers of an odd divisor. -/

def tower (m d : ℕ) : List ℕ := (List.range (m + 1)).map (fun j => 2 ^ j * d)

def towers (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: B => tower m d ++ towers m B

theorem mem_tower {m d x : ℕ} : x ∈ tower m d ↔ ∃ j, j < m + 1 ∧ x = 2 ^ j * d := by
  simp only [tower, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

theorem mem_towers {m x : ℕ} : ∀ {B : List ℕ},
    x ∈ towers m B ↔ ∃ d ∈ B, ∃ j, j < m + 1 ∧ x = 2 ^ j * d
  | [] => by simp [towers]
  | d :: B => by
    rw [towers, List.mem_append, mem_tower, mem_towers]
    constructor
    · rintro (h | ⟨d', hd', h⟩)
      · exact ⟨d, by simp, h⟩
      · exact ⟨d', List.mem_cons_of_mem _ hd', h⟩
    · rintro ⟨d', hd', h⟩
      rcases List.mem_cons.1 hd' with hd' | hd'
      · subst hd'
        exact Or.inl h
      · exact Or.inr ⟨d', hd', h⟩

theorem tower_ne {m d : ℕ} (hd : Odd d) : (tower m d).Pairwise (· ≠ ·) := by
  unfold tower
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {i j} hij h =>
    absurd (two_pow_mul_odd_inj hd hd h).1 (Nat.ne_of_lt hij))

theorem towers_ne {m : ℕ} : ∀ {B : List ℕ}, B.Pairwise (· ≠ ·) → (∀ d ∈ B, Odd d) →
    (towers m B).Pairwise (· ≠ ·)
  | [], _, _ => List.Pairwise.nil
  | d :: B, hnd, hodd => by
    rw [towers, List.pairwise_append]
    refine ⟨tower_ne (hodd d (by simp)),
      towers_ne hnd.of_cons (fun e he => hodd e (List.mem_cons_of_mem _ he)), ?_⟩
    intro x hx y hy hxy
    obtain ⟨j, -, rfl⟩ := mem_tower.1 hx
    obtain ⟨e, he, l, -, rfl⟩ := mem_towers.1 hy
    have hde := (two_pow_mul_odd_inj (hodd d (by simp))
      (hodd e (List.mem_cons_of_mem _ he)) hxy).2
    exact (List.pairwise_cons.1 hnd).1 e he hde

theorem tower_sum (m d : ℕ) : (tower m d).sum = (2 ^ (m + 1) - 1) * d := by
  have key : ∀ m, (tower m d).sum + d = 2 ^ (m + 1) * d := by
    intro m
    induction m with
    | zero =>
      simp [tower]
      omega
    | succ m ih =>
      have e : tower (m + 1) d = tower m d ++ [2 ^ (m + 1) * d] := by
        unfold tower
        rw [List.range_succ (n := m + 1), List.map_append, List.map_singleton]
      rw [e, List.sum_append, List.sum_singleton]
      have h5 : 2 ^ (m + 1 + 1) * d = 2 * (2 ^ (m + 1) * d) := by rw [pow_succ]; ring
      omega
  have h1 := key m
  have h2 : (2 ^ (m + 1) - 1) * d = 2 ^ (m + 1) * d - d := by rw [Nat.sub_mul, one_mul]
  omega

theorem towers_sum (m : ℕ) : ∀ B : List ℕ, (towers m B).sum = (2 ^ (m + 1) - 1) * B.sum
  | [] => by simp [towers]
  | d :: B => by
    rw [towers, List.sum_append, tower_sum, towers_sum m B, List.sum_cons, Nat.mul_add]

/- The all-divisor blocks of `2^m * q` in terms of the odd blocks of `q`. -/

def oddPred (m : ℕ) (B : List ℕ) (x : ℕ) : Bool :=
  B.any fun d => (List.range (m + 1)).any fun j => x == 2 ^ j * d

def allBlock (m q : ℕ) (B : List ℕ) : List ℕ := (divisors (2 ^ m * q)).filter (oddPred m B)

theorem mem_oddPred {m : ℕ} {B : List ℕ} {x : ℕ} :
    oddPred m B x = true ↔ ∃ d ∈ B, ∃ j, j < m + 1 ∧ x = 2 ^ j * d := by
  simp [oddPred, List.any_eq_true, List.mem_range]

theorem mem_allBlock {m q : ℕ} (hq : 0 < q) {B : List ℕ} (hB : ∀ d ∈ B, d ∈ divisors q)
    {x : ℕ} : x ∈ allBlock m q B ↔ ∃ d ∈ B, ∃ j, j < m + 1 ∧ x = 2 ^ j * d := by
  unfold allBlock
  rw [List.mem_filter, mem_oddPred, mem_divisors (Nat.mul_pos (Nat.two_pow_pos m) hq)]
  constructor
  · exact fun h => h.2
  · rintro ⟨d, hd, j, hj, rfl⟩
    have hd' := (mem_divisors hq).1 (hB d hd)
    exact ⟨⟨Nat.mul_pos (Nat.two_pow_pos j) hd'.1,
      Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hd'.2⟩, d, hd, j, hj, rfl⟩

theorem allBlock_sep {m q : ℕ} (hq : 0 < q) {B B' : List ℕ} (hB : ∀ d ∈ B, d ∈ divisors q)
    (hB' : ∀ d ∈ B', d ∈ divisors q) (h : ∀ d ∈ B, ∀ e ∈ B', 2 ^ (m + 1) * d < e)
    {x y : ℕ} (hx : x ∈ allBlock m q B) (hy : y ∈ allBlock m q B') : 2 * x < y := by
  obtain ⟨d, hd, j, hj, rfl⟩ := (mem_allBlock hq hB).1 hx
  obtain ⟨e, he, l, hl, rfl⟩ := (mem_allBlock hq hB').1 hy
  have h1 : 2 * (2 ^ j * d) ≤ 2 ^ (m + 1) * d := by
    rw [← mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : e ≤ 2 ^ l * e := Nat.le_mul_of_pos_left e (Nat.two_pow_pos l)
  have h3 := h d hd e he
  omega

theorem allBlock_gap {m q : ℕ} (hq : 0 < q) {B : List ℕ} (hB : ∀ d ∈ B, d ∈ divisors q)
    (hsB : B.Pairwise (· < ·)) (hnc : NoCut (ratioCut (2 ^ (m + 1))) B) :
    ∀ x ∈ allBlock m q B, ∀ y ∈ allBlock m q B, x < y →
      ∃ z ∈ allBlock m q B, x < z ∧ z ≤ 2 * x := by
  intro x hx y hy hxy
  obtain ⟨d, hd, j, hj, rfl⟩ := (mem_allBlock hq hB).1 hx
  obtain ⟨e, he, l, hl, rfl⟩ := (mem_allBlock hq hB).1 hy
  have hd0 : 0 < d := ((mem_divisors hq).1 (hB d hd)).1
  have hpos : 0 < 2 ^ j * d := Nat.mul_pos (Nat.two_pow_pos j) hd0
  have hz : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by rw [pow_succ]; ring
  by_cases hjm : j < m
  · exact ⟨_, (mem_allBlock hq hB).2 ⟨d, hd, j + 1, by omega, rfl⟩, by omega, by omega⟩
  · have hjm' : j = m := by omega
    have hde : d < e := by
      by_contra hcon
      have hed : e ≤ d := by omega
      have : 2 ^ l * e ≤ 2 ^ j * d :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hed
      omega
    obtain ⟨e', he', hde', hcut⟩ := succ_of_noCut B hsB hnc d hd e he hde
    have he'le : e' ≤ 2 ^ (m + 1) * d := by
      simp only [ratioCut, decide_eq_false_iff_not] at hcut
      omega
    have hzm : 2 ^ (m + 1) * d = 2 * (2 ^ j * d) := by rw [hjm', pow_succ]; ring
    have hlt : 2 ^ j * d < 2 ^ j * e' := (Nat.mul_lt_mul_left (Nat.two_pow_pos j)).2 hde'
    obtain ⟨i, hi, h1, h2⟩ := tower_hit e' (2 ^ j * d) j (by omega) hlt
    exact ⟨2 ^ i * e', (mem_allBlock hq hB).2 ⟨e', he', i, by omega, rfl⟩, h1, h2⟩

theorem allBlocks_eq {m q : ℕ} (hq : Odd q) :
    groupByThreshold 2 (divisors (2 ^ m * q)) =
      (groupByThreshold (2 ^ (m + 1)) (divisors q)).map (allBlock m q) := by
  have hq0 : 0 < q := hq.pos
  have hn0 : 0 < 2 ^ m * q := Nat.mul_pos (Nat.two_pow_pos m) hq0
  have hs := divisors_sorted q
  obtain ⟨hflat, hspec⟩ := blocks_spec (ratioCut (2 ^ (m + 1))) (divisors q)
  have hpw := blocks_pairwise (2 ^ (m + 1)) (divisors q) hs
  have hmemB : ∀ B ∈ blocks (ratioCut (2 ^ (m + 1))) (divisors q), ∀ d ∈ B, d ∈ divisors q :=
    fun B hB d hd => by
      rw [← hflat]
      exact List.mem_flatten.2 ⟨B, hB, hd⟩
  have hsortB : ∀ B ∈ blocks (ratioCut (2 ^ (m + 1))) (divisors q), B.Pairwise (· < ·) := by
    have h := hs
    rw [← hflat, List.pairwise_flatten] at h
    exact h.1
  have hsep := hpw.imp_of_mem
    (S := fun L L' => ∀ x ∈ allBlock m q L, ∀ y ∈ allBlock m q L', 2 * x < y)
    (fun hB hB' h x hx y hy => allBlock_sep hq0 (hmemB _ hB) (hmemB _ hB') h hx hy)
  have hne : ∀ L ∈ (blocks (ratioCut (2 ^ (m + 1))) (divisors q)).map (allBlock m q),
      L ≠ [] ∧ NoCut (ratioCut 2) L := by
    intro L hL
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hL
    obtain ⟨hBne, hBnc⟩ := hspec B hB
    obtain ⟨d, B', hdB⟩ := List.exists_cons_of_ne_nil hBne
    refine ⟨?_, noCut_of_gap _ ((divisors_sorted _).filter _)
      (allBlock_gap hq0 (hmemB _ hB) (hsortB _ hB) hBnc)⟩
    have hdmem : d ∈ B := by rw [hdB]; simp
    have : d ∈ allBlock m q B :=
      (mem_allBlock hq0 (hmemB _ hB)).2 ⟨d, hdmem, 0, by omega, by simp⟩
    exact List.ne_nil_of_mem this
  have hjn : Junctions (ratioCut 2)
      ((blocks (ratioCut (2 ^ (m + 1))) (divisors q)).map (allBlock m q)) := by
    apply junctions_of_pairwise
    rw [List.pairwise_map]
    exact hsep.imp (fun h x hx y hy => by simpa [ratioCut] using h x hx y hy)
  have hflatA : ((blocks (ratioCut (2 ^ (m + 1))) (divisors q)).map (allBlock m q)).flatten =
      divisors (2 ^ m * q) := by
    apply pairwise_lt_eq
    · rw [List.pairwise_flatten, List.pairwise_map]
      refine ⟨fun l hl => ?_, hsep.imp (fun h x hx y hy => by have := h x hx y hy; omega)⟩
      obtain ⟨B, _, rfl⟩ := List.mem_map.1 hl
      exact (divisors_sorted _).filter _
    · exact divisors_sorted _
    · intro x
      constructor
      · intro hx
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
        obtain ⟨B, _, rfl⟩ := List.mem_map.1 hl
        exact (List.mem_filter.1 hxl).1
      · intro hx
        obtain ⟨hx0, hxd⟩ := (mem_divisors hn0).1 hx
        obtain ⟨j, hj, e, he, rfl⟩ := dvd_two_pow_mul hxd
        have he0 : 0 < e := by
          rcases Nat.eq_zero_or_pos e with h | h
          · subst h
            simp at hx0
          · exact h
        have heq : e ∈ divisors q := (mem_divisors hq0).2 ⟨he0, he⟩
        rw [← hflat] at heq
        obtain ⟨B, hB, heB⟩ := List.mem_flatten.1 heq
        exact List.mem_flatten.2 ⟨allBlock m q B, List.mem_map.2 ⟨B, hB, rfl⟩,
          (mem_allBlock hq0 (hmemB _ hB)).2 ⟨e, heB, j, by omega, rfl⟩⟩
  have key := blocks_flatten_eq (ratioCut 2) _ hne hjn
  rw [hflatA] at key
  exact key

theorem allBlock_sum {m q : ℕ} (hq : Odd q) {B : List ℕ} (hB : ∀ d ∈ B, d ∈ divisors q)
    (hsB : B.Pairwise (· < ·)) : (allBlock m q B).sum = (2 ^ (m + 1) - 1) * B.sum := by
  have hq0 : 0 < q := hq.pos
  have hodd : ∀ d ∈ B, Odd d := fun d hd => Odd.of_dvd_nat hq ((mem_divisors hq0).1 (hB d hd)).2
  have hn1 : (allBlock m q B).Nodup := ((divisors_sorted _).filter _).imp Nat.ne_of_lt
  have hn2 : (towers m B).Nodup := towers_ne (hsB.imp Nat.ne_of_lt) hodd
  have hperm : (allBlock m q B).Perm (towers m B) := by
    rw [List.perm_ext_iff_of_nodup hn1 hn2]
    intro x
    rw [mem_allBlock hq0 hB, mem_towers]
  rw [hperm.sum_eq, towers_sum]

/- Reversal of the odd blocks under `d ↦ q / d`. -/

theorem divisors_reverse {q : ℕ} (hq : 0 < q) :
    ((divisors q).map (q / ·)).reverse = divisors q := by
  apply pairwise_lt_eq
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (divisors_sorted q).imp_of_mem (fun {a b} ha hb hab => ?_)
    have ha' := (mem_divisors hq).1 ha
    have hb' := (mem_divisors hq).1 hb
    exact quot_lt_quot_of_dvd hq ha'.2 hb'.2 ha'.1 hab
  · exact divisors_sorted q
  · intro x
    rw [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' := (mem_divisors hq).1 ha
      exact (mem_divisors hq).2 ⟨Nat.div_pos (Nat.le_of_dvd hq ha'.2) ha'.1,
        Nat.div_dvd_of_dvd ha'.2⟩
    · intro hx
      have hx' := (mem_divisors hq).1 hx
      refine ⟨q / x, (mem_divisors hq).2 ⟨Nat.div_pos (Nat.le_of_dvd hq hx'.2) hx'.1,
        Nat.div_dvd_of_dvd hx'.2⟩, ?_⟩
      exact Nat.div_div_self hx'.2 (Nat.pos_iff_ne_zero.1 hq)

theorem blocks_reverse {q T : ℕ} (hq : 0 < q) :
    (blocks (ratioCut T) (divisors q)).reverse =
      (blocks (ratioCut T) (divisors q)).map (fun B => (B.map (q / ·)).reverse) := by
  obtain ⟨hflat, hspec⟩ := blocks_spec (ratioCut T) (divisors q)
  have hpw := blocks_pairwise T (divisors q) (divisors_sorted q)
  have hmemB : ∀ B ∈ blocks (ratioCut T) (divisors q), ∀ d ∈ B, d ∈ divisors q :=
    fun B hB d hd => by
      rw [← hflat]
      exact List.mem_flatten.2 ⟨B, hB, hd⟩
  have hflat2 : ((blocks (ratioCut T) (divisors q)).map
      (fun B => (B.map (q / ·)).reverse)).reverse.flatten = divisors q := by
    rw [List.flatten_reverse, List.map_map]
    have hfun : (List.reverse ∘ fun B : List ℕ => (B.map (q / ·)).reverse) =
        List.map (q / ·) := by
      funext B
      simp
    rw [hfun, ← List.map_flatten, hflat, divisors_reverse hq]
  have key := blocks_flatten_eq (ratioCut T)
    ((blocks (ratioCut T) (divisors q)).map (fun B => (B.map (q / ·)).reverse)).reverse
    (by
      intro L hL
      rw [List.mem_reverse] at hL
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hL
      obtain ⟨hne, hnc⟩ := hspec B hB
      refine ⟨by simpa using hne, ?_⟩
      unfold NoCut at hnc ⊢
      rw [List.isChain_reverse, List.isChain_map]
      exact hnc.imp_of_mem_imp (fun a b ha hb h => by
        have ha' := (mem_divisors hq).1 (hmemB B hB a ha)
        have hb' := (mem_divisors hq).1 (hmemB B hB b hb)
        simp only [ratioCut, decide_eq_false_iff_not] at h ⊢
        rwa [cut_flip hq ha'.2 hb'.2 ha'.1 hb'.1]))
    (by
      apply junctions_of_pairwise
      rw [List.pairwise_reverse, List.pairwise_map]
      refine hpw.imp_of_mem (fun {B B'} hB hB' h => ?_)
      intro x hx y hy
      rw [List.mem_reverse, List.mem_map] at hx hy
      obtain ⟨e, he, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      have hd' := (mem_divisors hq).1 (hmemB B hB d hd)
      have he' := (mem_divisors hq).1 (hmemB B' hB' e he)
      simp only [ratioCut, decide_eq_true_eq]
      rw [cut_flip hq hd'.2 he'.2 hd'.1 he'.1]
      exact h d hd e he)
  rw [hflat2] at key
  have key2 := congrArg List.reverse key
  rw [List.reverse_reverse] at key2
  exact key2

/- The part list of `2^m * q`. -/

def W (q : ℕ) (B : List ℕ) : ℕ := (B.sum + (B.map (q / ·)).sum) / 2

theorem even_sum_add {q : ℕ} (hq : Odd q) : ∀ B : List ℕ, (∀ d ∈ B, d ∣ q) →
    ∃ w, B.sum + (B.map (q / ·)).sum = 2 * w
  | [], _ => ⟨0, by simp⟩
  | d :: B, h => by
    obtain ⟨w, hw⟩ := even_sum_add hq B (fun e he => h e (List.mem_cons_of_mem _ he))
    have hd : d ∣ q := h d (by simp)
    obtain ⟨a, ha⟩ := Odd.of_dvd_nat hq hd
    obtain ⟨b, hb⟩ := Odd.of_dvd_nat hq (Nat.div_dvd_of_dvd hd)
    refine ⟨w + a + b + 1, ?_⟩
    simp only [List.sum_cons, List.map_cons]
    generalize q / d = r at hb ⊢
    omega

theorem parts_formula {m q : ℕ} (hq : Odd q) :
    parts (2 ^ m * q) = (groupByThreshold (2 ^ (m + 1)) (divisors q)).map
      (fun B => (2 ^ (m + 1) - 1) * W q B) := by
  have hq0 : 0 < q := hq.pos
  obtain ⟨hflat, _⟩ := blocks_spec (ratioCut (2 ^ (m + 1))) (divisors q)
  have hmemB : ∀ B ∈ blocks (ratioCut (2 ^ (m + 1))) (divisors q), ∀ d ∈ B, d ∈ divisors q :=
    fun B hB d hd => by
      rw [← hflat]
      exact List.mem_flatten.2 ⟨B, hB, hd⟩
  have hsortB : ∀ B ∈ blocks (ratioCut (2 ^ (m + 1))) (divisors q), B.Pairwise (· < ·) := by
    have h := divisors_sorted q
    rw [← hflat, List.pairwise_flatten] at h
    exact h.1
  have hS : twoDenseSums (2 ^ m * q) = (groupByThreshold (2 ^ (m + 1)) (divisors q)).map
      (fun B => (2 ^ (m + 1) - 1) * B.sum) := by
    unfold twoDenseSums
    rw [allBlocks_eq hq, List.map_map]
    apply List.map_congr_left
    intro B hB
    exact allBlock_sum hq (hmemB B hB) (hsortB B hB)
  have hR : (twoDenseSums (2 ^ m * q)).reverse =
      (groupByThreshold (2 ^ (m + 1)) (divisors q)).map
        (fun B => (2 ^ (m + 1) - 1) * (B.map (q / ·)).sum) := by
    rw [hS, ← List.map_reverse]
    unfold groupByThreshold
    rw [blocks_reverse hq0, List.map_map]
    apply List.map_congr_left
    intro B _
    simp [List.sum_reverse]
  unfold parts
  rw [hR, hS, List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro B hB
  obtain ⟨w, hw⟩ := even_sum_add hq B
    (fun d hd => ((mem_divisors hq0).1 (hmemB B hB d hd)).2)
  show ((2 ^ (m + 1) - 1) * B.sum + (2 ^ (m + 1) - 1) * (B.map (q / ·)).sum) / 2 =
    (2 ^ (m + 1) - 1) * W q B
  unfold W
  rw [← Nat.mul_add, hw, Nat.mul_div_cancel_left w (by norm_num : 0 < 2),
    show (2 ^ (m + 1) - 1) * (2 * w) = 2 * ((2 ^ (m + 1) - 1) * w) by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

theorem ratio_witness (old new : List ℕ) (num den : ℕ) (hd : 0 < den) (h : den < num)
    (wc : new.map (den * ·) = old.map (num * ·)) :
    ∃ c : ℚ, 1 < c ∧ new.map (fun x => (x : ℚ)) = old.map (fun x => c * (x : ℚ)) := by
  have hd' : (den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hd)
  refine ⟨(num : ℚ) / den, ?_, ?_⟩
  · rw [one_lt_div (by exact_mod_cast hd)]
    exact_mod_cast h
  · have key : ∀ (o n : List ℕ), n.map (den * ·) = o.map (num * ·) →
        n.map (fun x => (x : ℚ)) = o.map (fun x => (num : ℚ) / den * (x : ℚ)) := by
      intro o
      induction o with
      | nil =>
        intro n hn
        cases n with
        | nil => rfl
        | cons b n => simp at hn
      | cons a o ih =>
        intro n hn
        cases n with
        | nil => simp at hn
        | cons b n =>
          have h1 : den * b = num * a := by
            have := congrArg List.head? hn
            simpa using this
          have h2 : n.map (den * ·) = o.map (num * ·) := by
            have := congrArg List.tail hn
            simpa using this
          have hq : ((den * b : ℕ) : ℚ) = ((num * a : ℕ) : ℚ) := by rw [h1]
          push_cast at hq
          have hb : (b : ℚ) = (num : ℚ) / den * (a : ℚ) := by
            rw [div_mul_eq_mul_div, eq_div_iff hd']
            linear_combination hq
          have ht := ih n h2
          show ((b : ℚ) :: n.map (fun x => (x : ℚ))) =
            ((num : ℚ) / den * (a : ℚ)) :: o.map (fun x => (num : ℚ) / den * (x : ℚ))
          rw [hb, ht]
    exact key old new wc

theorem main_claim :
    ∀ k : ℕ, 0 < k → (parts k).length = (parts (2 * k)).length →
      ∃ c : ℚ, 1 < c ∧
        (parts (2 * k)).map (fun x => (x : ℚ)) =
          (parts k).map (fun x => c * (x : ℚ)) := by
  intro k hk hlen
  obtain ⟨m, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.1 hk)
  have h2k : 2 * (2 ^ m * q) = 2 ^ (m + 1) * q := by rw [pow_succ]; ring
  rw [h2k] at hlen ⊢
  rw [parts_formula hq, parts_formula hq] at hlen
  rw [parts_formula hq, parts_formula hq]
  simp only [List.length_map] at hlen
  have hT : 2 ^ (m + 1) ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hblocks := groupByThreshold_eq_of_length_eq hT (divisors q) hlen
  rw [← hblocks]
  have h1 : 2 ≤ 2 ^ (m + 1) := by
    have := Nat.two_pow_pos m
    rw [pow_succ]
    omega
  have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  refine ratio_witness _ _ (2 ^ (m + 1 + 1) - 1) (2 ^ (m + 1) - 1) (by omega) (by omega) ?_
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro B _
  exact Nat.mul_left_comm _ _ _

end OMA.S_oeis_a390626

theorem OMA.solution : type_of% @OMA.S_oeis_a390626.main := by
  exact OMA.S_oeis_a390626.main_claim
