import OMAStatements.S_oeis_a272909
import Mathlib

/-!
# OEIS A272909: the gap between consecutive products of two Lucas numbers is a product of two Lucas numbers or of two Fibonacci numbers

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Two identities: L_i*L_j = L_(i+j) + (-1)^i*L_(j-i) for 1 <= i <= j, and L_(r+4) - L_r = 5*F_(r+2).
The products are 1, 3, 4 followed by blocks B_s (s >= 4) consisting of L_s and the products
L_i*L_(s-i), 2 <= i <= s/2. Inside B_s, in increasing order: the odd i >= 3 in increasing order
(values L_s - L_(s-2i)), then L_s, then the even i in decreasing order down to 2 (values L_s +
L_(s-2i)). The block B_s ends at L_2*L_(s-2) = 3L_(s-2) and B_(s+1) starts at L_3*L_(s-2) = 4L_(s-2)
(s >= 5), so the blocks follow one another. Gaps: between neighbours of the same parity, L_(r+4) -
L_r = F_5*F_(r+2); next to the central term L_s, a Lucas number L_r with r in {0,1,2,3}, which is
L_1*L_r, or 2 = F_1*F_3 when r = 0; between blocks, L_(s-2) = L_1*L_(s-2); among the first terms 1,
3, 4, 7, 9, 11, 12 the gaps are 1, 2 or 3.
-/

open OMA.S_oeis_a272909

namespace OMA.A272909Proof

lemma Lstep (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  rfl

lemma Lpos (n : ℕ) : 1 ≤ lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => norm_num [lucas]
  | more n h0 h1 => rw [Lstep]; omega

lemma Lstrict : StrictMono (fun n => lucas (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change lucas (n + 1) < lucas (n + 2)
  rw [Lstep]
  have := Lpos n
  omega

lemma Lmono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  have := Lstrict.monotone (show a - 1 ≤ b - 1 by omega)
  simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel (show 1 ≤ b by omega)] using this

lemma Lgap {a b : ℕ} (h : a + 2 ≤ b) : lucas a < lucas b := by
  by_cases ha : a = 0
  · subst a
    have := Lmono (by omega : 1 ≤ 2) h
    norm_num [lucas] at *
    omega
  · have := Lstrict (show a - 1 < b - 1 by omega)
    simpa [Nat.sub_add_cancel (show 1 ≤ a by omega),
      Nat.sub_add_cancel (show 1 ≤ b by omega)] using this

lemma Lpar_le {a b : ℕ} (h : a ≤ b) (hp : a % 2 = b % 2) : lucas a ≤ lucas b := by
  by_cases he : a = b
  · simp [he]
  · exact le_of_lt (Lgap (by omega))

lemma Lfour (n : ℕ) : lucas (n + 4) = lucas n + 5 * Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas, Nat.fib_add_two]
  | one => norm_num [lucas, Nat.fib_add_two]
  | more n h0 h1 =>
    have hL := Lstep (n + 4)
    have hF := Nat.fib_add_two (n := n + 2)
    have hbase := Lstep n
    change lucas (n + 6) = lucas (n + 2) + 5 * Nat.fib (n + 4)
    nlinarith

lemma Zstep (n : ℕ) : (lucas (n + 2) : ℤ) = lucas (n + 1) + lucas n := by
  rw [Lstep, Nat.cast_add]

lemma signed_product (i : ℕ) : ∀ j : ℕ, i ≤ j →
    (lucas i : ℤ) * lucas j = lucas (i + j) + (-1 : ℤ) ^ i * lucas (j - i) := by
  induction i using Nat.twoStepInduction with
  | zero => intro j hj; norm_num [lucas]; ring
  | one =>
    intro j hj
    have h := Zstep (j - 1)
    rw [show j - 1 + 2 = 1 + j by omega, Nat.sub_add_cancel hj] at h
    norm_num [lucas]
    omega
  | more i h0 h1 =>
    intro j hj
    have h0' := h0 j (by omega)
    have h1' := h1 j (by omega)
    have hr := Zstep (j - (i + 2))
    rw [show j - (i + 2) + 2 = j - i by omega,
      show j - (i + 2) + 1 = j - (i + 1) by omega] at hr
    have hs := Zstep (i + j)
    rw [show i + j + 2 = i + 2 + j by omega,
      show i + j + 1 = i + 1 + j by omega] at hs
    rw [Zstep, add_mul, h0', h1']
    simp only [pow_succ]
    rw [hr]
    nlinarith

lemma product_even {i j : ℕ} (hij : i ≤ j) (hi : i % 2 = 0) :
    lucas i * lucas j = lucas (i + j) + lucas (j - i) := by
  have h := signed_product i j hij
  have hp : (-1 : ℤ) ^ i = 1 := by
    exact Even.neg_one_pow (Nat.even_iff.mpr hi)
  rw [hp, one_mul] at h
  exact_mod_cast h

lemma product_odd {i j : ℕ} (hij : i ≤ j) (hi : i % 2 = 1) :
    lucas i * lucas j + lucas (j - i) = lucas (i + j) := by
  have h := signed_product i j hij
  have hp : (-1 : ℤ) ^ i = -1 := by
    exact Odd.neg_one_pow (Nat.odd_iff.mpr hi)
  rw [hp] at h
  have h' : (lucas i : ℤ) * lucas j + lucas (j - i) = lucas (i + j) := by linarith
  exact_mod_cast h'

def Good (n : ℕ) : Prop := IsLucasProduct n ∨ IsFibProduct n

lemma good_L (n : ℕ) : Good (lucas n) := by
  by_cases h : n = 0
  · subst n
    right
    exact ⟨1, 3, by omega, by omega, by norm_num [lucas, Nat.fib_add_two]⟩
  · left
    exact ⟨1, n, by omega, by omega, by norm_num [lucas]⟩

lemma good_four (n : ℕ) : Good (lucas (n + 4) - lucas n) := by
  right
  refine ⟨5, n + 2, by omega, by omega, ?_⟩
  rw [Lfour]
  norm_num [Nat.fib_add_two]

-- The residual records the distance from the central Lucas number.
def Block (s x : ℕ) : Prop :=
  x = lucas s ∨
  (∃ r, r + 4 ≤ s ∧ (s - r) % 4 = 0 ∧ x = lucas s + lucas r) ∨
  (∃ r, r + 6 ≤ s ∧ (s - r) % 4 = 2 ∧ x + lucas r = lucas s)

lemma block_product {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    Block (i + j) (lucas i * lucas j) := by
  by_cases hp : i % 2 = 0
  · exact Or.inr (Or.inl ⟨j - i, by omega, by omega, product_even hij hp⟩)
  · exact Or.inr (Or.inr ⟨j - i, by omega, by omega, product_odd hij (by omega)⟩)

lemma central_product {s : ℕ} (hs : 1 ≤ s) : IsLucasProduct (lucas s) := by
  exact ⟨1, s, by omega, hs, by norm_num [lucas]⟩

lemma plus_product {s r : ℕ} (hr : r + 4 ≤ s) (hp : (s - r) % 4 = 0) :
    IsLucasProduct (lucas s + lucas r) := by
  let i := (s - r) / 2
  have hi : 2 ≤ i := by dsimp [i]; omega
  have hs : i + (i + r) = s := by dsimp [i]; omega
  have he : i % 2 = 0 := by dsimp [i]; omega
  refine ⟨i, i + r, by omega, by omega, ?_⟩
  rw [product_even (by omega) he, hs, Nat.add_sub_cancel_left]

lemma minus_product {s r x : ℕ} (hr : r + 6 ≤ s) (hp : (s - r) % 4 = 2)
    (hx : x + lucas r = lucas s) : IsLucasProduct x := by
  let i := (s - r) / 2
  have hi : 3 ≤ i := by dsimp [i]; omega
  have hs : i + (i + r) = s := by dsimp [i]; omega
  have he : i % 2 = 1 := by dsimp [i]; omega
  refine ⟨i, i + r, by omega, by omega, ?_⟩
  have h := product_odd (show i ≤ i + r by omega) he
  rw [hs, Nat.add_sub_cancel_left] at h
  omega

lemma block_isProduct {s x : ℕ} (hs : 1 ≤ s) (hx : Block s x) : IsLucasProduct x := by
  rcases hx with hx | ⟨r, hr, hp, hx⟩ | ⟨r, hr, hp, hx⟩
  · rw [hx]; exact central_product hs
  · rw [hx]; exact plus_product hr hp
  · exact minus_product hr hp hx

lemma product_class {x : ℕ} (hx : IsLucasProduct x) (hlarge : 16 ≤ x) :
    ∃ s, 6 ≤ s ∧ Block s x := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  wlog hab : a ≤ b generalizing a b
  · have h := this b a hb ha (by nlinarith) (by omega)
    simpa [Nat.mul_comm] using h
  by_cases h1 : a = 1
  · subst a
    simp only [show lucas 1 = 1 from rfl, one_mul] at hlarge ⊢
    have hs : 6 ≤ b := by
      by_contra hn
      have h := Lmono hb (show b ≤ 5 by omega)
      norm_num [lucas] at h
      omega
    exact ⟨b, hs, Or.inl rfl⟩
  · have h2 : 2 ≤ a := by omega
    have hs : 6 ≤ a + b := by
      by_contra hn
      have hLa := Lmono ha (show a ≤ 2 by omega)
      have hLb := Lmono hb (show b ≤ 3 by omega)
      norm_num [lucas] at hLa hLb
      nlinarith
    exact ⟨a + b, hs, block_product h2 hab⟩

lemma upper_identity (n : ℕ) : lucas (n + 4) + lucas n = 3 * lucas (n + 2) := by
  have := Lstep n
  have := Lstep (n + 1)
  have := Lstep (n + 2)
  norm_num only [Nat.add_assoc] at *
  omega

lemma lower_identity (n : ℕ) : lucas (n + 6) = 4 * lucas (n + 3) + lucas n := by
  have := Lstep n
  have := Lstep (n + 1)
  have := Lstep (n + 2)
  have := Lstep (n + 3)
  have := Lstep (n + 4)
  norm_num only [Nat.add_assoc] at *
  omega

lemma block_upper {s x : ℕ} (hs : 6 ≤ s) (hx : Block s x) :
    x ≤ 3 * lucas (s - 2) := by
  have h := upper_identity (s - 4)
  rw [show s - 4 + 4 = s by omega, show s - 4 + 2 = s - 2 by omega] at h
  rcases hx with hx | ⟨r, hr, hp, hx⟩ | ⟨r, hr, hp, hx⟩
  · omega
  · have := Lpar_le (show r ≤ s - 4 by omega) (show r % 2 = (s - 4) % 2 by omega)
    omega
  · omega

lemma block_lower {s x : ℕ} (hs : 6 ≤ s) (hx : Block s x) :
    4 * lucas (s - 3) ≤ x := by
  have h := lower_identity (s - 6)
  rw [show s - 6 + 6 = s by omega, show s - 6 + 3 = s - 3 by omega] at h
  rcases hx with hx | ⟨r, hr, hp, hx⟩ | ⟨r, hr, hp, hx⟩
  · omega
  · omega
  · have := Lpar_le (show r ≤ s - 6 by omega) (show r % 2 = (s - 6) % 2 by omega)
    omega

lemma block_order {s t x y : ℕ} (hs : 6 ≤ s) (hst : s < t)
    (hx : Block s x) (hy : Block t y) : x < y := by
  have hu := block_upper hs hx
  have hl := block_lower (by omega) hy
  have hm := Lmono (show 1 ≤ s - 2 by omega) (show s - 2 ≤ t - 3 by omega)
  have hp := Lpos (s - 2)
  omega

lemma same_block {s c d : ℕ} (hs : 6 ≤ s) (hc : Block s c) (hd : Block s d)
    (hcd : c < d)
    (hgap : ∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) : Good (d - c) := by
  rcases hc with hc | ⟨r, hr, hpr, hc⟩ | ⟨r, hr, hpr, hc⟩
  · rcases hd with hd | ⟨q, hq, hpq, hd⟩ | ⟨q, hq, hpq, hd⟩
    · omega
    · have he : d - c = lucas q := by omega
      rw [he]; exact good_L q
    · omega
  · rcases hd with hd | ⟨q, hq, hpq, hd⟩ | ⟨q, hq, hpq, hd⟩
    · omega
    · have hrq : r < q := by
        by_contra hn
        have hm := Lpar_le (show q ≤ r by omega) (show q % 2 = r % 2 by omega)
        omega
      have he : q = r + 4 := by
        by_contra hn
        have hsep : r + 8 ≤ q := by omega
        have heprod := plus_product (show r + 4 + 4 ≤ s by omega)
          (show (s - (r + 4)) % 4 = 0 by omega)
        have hleft := Lgap (show r + 2 ≤ r + 4 by omega)
        have hright := Lgap (show r + 4 + 2 ≤ q by omega)
        exact hgap (lucas s + lucas (r + 4)) (by omega) (by omega) heprod
      have hdif : d - c = lucas (r + 4) - lucas r := by rw [he] at hd; omega
      rw [hdif]; exact good_four r
    · omega
  · rcases hd with hd | ⟨q, hq, hpq, hd⟩ | ⟨q, hq, hpq, hd⟩
    · have he : d - c = lucas r := by omega
      rw [he]; exact good_L r
    · have hpr' := Lpos r
      have hpq' := Lpos q
      exact False.elim (hgap (lucas s) (by omega) (by omega) (central_product (by omega)))
    · have hqr : q < r := by
        by_contra hn
        have hm := Lpar_le (show r ≤ q by omega) (show r % 2 = q % 2 by omega)
        omega
      have he : r = q + 4 := by
        by_contra hn
        have hsep : q + 8 ≤ r := by omega
        have hleft := Lgap (show q + 4 + 2 ≤ r by omega)
        have hright := Lgap (show q + 2 ≤ q + 4 by omega)
        have hbound := Lgap (show q + 4 + 2 ≤ s by omega)
        have heq : lucas s - lucas (q + 4) + lucas (q + 4) = lucas s :=
          Nat.sub_add_cancel (by omega)
        have heprod := minus_product (show q + 4 + 6 ≤ s by omega)
          (show (s - (q + 4)) % 4 = 2 by omega) heq
        exact hgap (lucas s - lucas (q + 4)) (by omega) (by omega) heprod
      have hdif : d - c = lucas (q + 4) - lucas q := by rw [he] at hc; omega
      rw [hdif]; exact good_four q

lemma max_block {s : ℕ} (hs : 6 ≤ s) : Block s (3 * lucas (s - 2)) := by
  have h := block_product (show 2 ≤ 2 by omega) (show 2 ≤ s - 2 by omega)
  norm_num [lucas] at h
  simpa [show 2 + (s - 2) = s by omega] using h

lemma min_block {s : ℕ} (hs : 6 ≤ s) : Block s (4 * lucas (s - 3)) := by
  have h := block_product (show 2 ≤ 3 by omega) (show 3 ≤ s - 3 by omega)
  norm_num [lucas] at h
  simpa [show 3 + (s - 3) = s by omega] using h

lemma different_blocks {s t c d : ℕ} (hs : 6 ≤ s) (hst : s < t)
    (hc : Block s c) (hd : Block t d)
    (hgap : ∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) : Good (d - c) := by
  have hmax := max_block hs
  have hmaxd := block_order hs hst hmax hd
  have hcmax := block_upper hs hc
  have hceq : c = 3 * lucas (s - 2) := by
    by_contra hn
    exact hgap (3 * lucas (s - 2)) (by omega) hmaxd (block_isProduct (by omega) hmax)
  have hnext : t = s + 1 := by
    by_contra hn
    have hmid : Block (s + 1) (lucas (s + 1)) := Or.inl rfl
    have hleft := block_order hs (show s < s + 1 by omega) hc hmid
    have hright := block_order (show 6 ≤ s + 1 by omega) (show s + 1 < t by omega) hmid hd
    exact hgap (lucas (s + 1)) hleft hright (central_product (by omega))
  have hmin := min_block (show 6 ≤ t by omega)
  have hmind := block_lower (show 6 ≤ t by omega) hd
  have hminc := block_order hs hst hc hmin
  have hdeq : d = 4 * lucas (t - 3) := by
    by_contra hn
    exact hgap (4 * lucas (t - 3)) hminc (by omega) (block_isProduct (by omega) hmin)
  have hindex : t - 3 = s - 2 := by omega
  have hdif : d - c = lucas (s - 2) := by rw [hceq, hdeq, hindex]; omega
  rw [hdif]; exact good_L (s - 2)

lemma small_product {x : ℕ} (hx : IsLucasProduct x) (hbound : x ≤ 16) :
    x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 7 ∨ x = 9 ∨ x = 11 ∨ x = 12 ∨ x = 16 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  have hpa := Lpos a
  have hpb := Lpos b
  have ha5 : a ≤ 5 := by
    by_contra hn
    have h := Lmono (show 1 ≤ 6 by omega) (show 6 ≤ a by omega)
    norm_num [lucas] at h
    nlinarith
  have hb5 : b ≤ 5 := by
    by_contra hn
    have h := Lmono (show 1 ≤ 6 by omega) (show 6 ≤ b by omega)
    norm_num [lucas] at h
    nlinarith
  interval_cases a <;> interval_cases b <;> norm_num [lucas] at *

lemma prefix_products : IsLucasProduct 3 ∧ IsLucasProduct 4 ∧ IsLucasProduct 7 ∧
    IsLucasProduct 9 ∧ IsLucasProduct 11 ∧ IsLucasProduct 12 ∧ IsLucasProduct 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 2, by omega, by omega, rfl⟩
  · exact ⟨1, 3, by omega, by omega, rfl⟩
  · exact ⟨1, 4, by omega, by omega, rfl⟩
  · exact ⟨2, 2, by omega, by omega, rfl⟩
  · exact ⟨1, 5, by omega, by omega, rfl⟩
  · exact ⟨2, 3, by omega, by omega, rfl⟩
  · exact ⟨3, 3, by omega, by omega, rfl⟩

lemma small_gap {c d : ℕ} (hc : IsLucasProduct c) (hd : IsLucasProduct d)
    (hsmall : c < 16) (hcd : c < d)
    (hgap : ∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) : Good (d - c) := by
  obtain ⟨p3, p4, p7, p9, p11, p12, p16⟩ := prefix_products
  have hd16 : d ≤ 16 := by
    by_contra hn
    exact hgap 16 hsmall (by omega) p16
  have hcs := small_product hc (by omega)
  have hds := small_product hd hd16
  have h3 : ¬ (c < 3 ∧ 3 < d) := fun h => hgap 3 h.1 h.2 p3
  have h4 : ¬ (c < 4 ∧ 4 < d) := fun h => hgap 4 h.1 h.2 p4
  have h7 : ¬ (c < 7 ∧ 7 < d) := fun h => hgap 7 h.1 h.2 p7
  have h9 : ¬ (c < 9 ∧ 9 < d) := fun h => hgap 9 h.1 h.2 p9
  have h11 : ¬ (c < 11 ∧ 11 < d) := fun h => hgap 11 h.1 h.2 p11
  have h12 : ¬ (c < 12 ∧ 12 < d) := fun h => hgap 12 h.1 h.2 p12
  have hdiff : d - c = 1 ∨ d - c = 2 ∨ d - c = 3 ∨ d - c = 4 := by omega
  rcases hdiff with h | h | h | h
  · rw [h]; exact good_L 1
  · rw [h]; exact good_L 0
  · rw [h]; exact good_L 2
  · rw [h]; exact good_L 3

end OMA.A272909Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a272909.main := by
  intro c d hc hd hcd hgap
  by_cases hsmall : c < 16
  · exact OMA.A272909Proof.small_gap hc hd hsmall hcd hgap
  · obtain ⟨s, hs, hcs⟩ := OMA.A272909Proof.product_class hc (by omega)
    obtain ⟨t, ht, hdt⟩ := OMA.A272909Proof.product_class hd (by omega)
    rcases lt_trichotomy s t with hst | heq | hts
    · exact OMA.A272909Proof.different_blocks hs hst hcs hdt hgap
    · subst t
      exact OMA.A272909Proof.same_block hs hcs hdt hcd hgap
    · have hdc := OMA.A272909Proof.block_order ht hts hdt hcs
      omega

