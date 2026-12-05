import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R2.H2
-- Credit: @muhuuh

/-!
# The two-digit carry test: size of the high digit, residue of the low digit

At a qualifying site `t = p * v` with two base-`p` digits `v = a * p + b`, the step asks for
`2b ≥ p` (low digit) or `2a ≥ p` (high digit). In terms of `t` alone:

* the high test holds as soon as `p^2 * (p+1) ≤ 2t` (`high_digit`), a condition on the size
  of `p` against `t` only;
* the low test is `p^2 ≤ 2 * (t % p^2)` (`low_digit`): `t` lies in the upper half of its
  residue class modulo `p^2`.

If `p^2 ∣ t` the low digit is `0`, so such a site can only pass through the high test.
Split the step into:

* `H1` (square sites, a sparse obstruction): a fixed fraction of the windows have every
  qualifying site with `p^2 ∣ t` satisfying `p^2 * (p+1) ≤ 2t`.
* `H2` (residues): among those windows, a fixed fraction has `p^2 ≤ 2 * (t % p^2)` at every
  qualifying site with `p^2 ∤ t`, `p^2 ≤ t` and `2t < p^2 * (p+1)`.

Small cutoffs are free: for `k ≤ 2` a qualifying site with `p^2 ≤ t` needs `N < t`, so only
the last nine windows can fail and the window `m = 9` always passes (`few_lost`). Both
hypotheses are therefore only asked for `k ≥ 3`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1

open Finset

/-- For cutoffs k ≥ 3, a fixed fraction of the windows of the step have every qualifying
site with p^2 ∣ t large enough for the high digit: p^2 * (p+1) ≤ 2t. -/
def H1 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 3 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    T.card ≤ D * (T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ∣ t → p^2 * (p+1) ≤ 2*t)).card

/-- For cutoffs k ≥ 3, among the windows of `H1` a fixed fraction have t in the upper half
of its residue class modulo p^2 at every qualifying site with p^2 ∤ t, p^2 ≤ t and
2t < p^2 * (p+1). -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 3 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    let X := T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ∣ t → p^2 * (p+1) ≤ 2*t)
    X.card ≤ D * (X.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → ¬ p^2 ∣ t → p^2 ≤ t →
        2*t < p^2 * (p+1) → p^2 ≤ 2 * (t % p^2))).card

/-- The high digit t / p^2 is at least p/2 once p^2 * (p+1) ≤ 2t. -/
theorem high_digit {p t : ℕ} (hp : 0 < p) (h : p^2 * (p+1) ≤ 2*t) : p ≤ 2 * (t/p/p) := by
  rw [Nat.div_div_eq_div_mul]
  by_contra hc
  push_neg at hc
  have hd := Nat.div_add_mod t (p*p)
  have hm := Nat.mod_lt t (Nat.mul_pos hp hp)
  have h1 : 2 * (t / (p*p)) + 2 ≤ p + 1 := by omega
  have h2 : t < p * p * (t / (p*p)) + p * p := by omega
  have h3 : p * p * (2 * (t / (p*p)) + 2) ≤ p * p * (p + 1) := Nat.mul_le_mul_left _ h1
  nlinarith

/-- The low digit (t/p) % p is at least p/2 when t lies in the upper half of its residue
class modulo p^2. -/
theorem low_digit {p t : ℕ} (hp : 0 < p) (hpt : p ∣ t) (h : p^2 ≤ 2 * (t % p^2)) :
    p ≤ 2 * (t/p % p) := by
  obtain ⟨v, rfl⟩ := hpt
  rw [Nat.mul_div_cancel_left v hp]
  rw [pow_two, Nat.mul_mod_mul_left] at h
  have h' : p * p ≤ p * (2 * (v % p)) := by linarith
  exact (Nat.mul_le_mul_left_iff hp).mp h'

/-- If the only windows that can fail lie in the last nine, and the window `9` passes,
at least a tenth of the windows pass. -/
theorem few_lost {N : ℕ} (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hA : A ⊆ range N) (h9 : 9 ∈ A) (hP9 : P 9) (hP : ∀ m ∈ A, m + 9 < N → P m) :
    A.card ≤ 10 * (A.filter P).card := by
  have sub : A ⊆ A.filter P ∪ Ico (N - 9) N := by
    intro m hm
    by_cases h : m + 9 < N
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hP m hm h⟩)
    · apply mem_union_right
      have := mem_range.mp (hA hm)
      rw [mem_Ico]
      omega
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h1
  have h2 : 0 < (A.filter P).card := card_pos.mpr ⟨9, mem_filter.mpr ⟨h9, hP9⟩⟩
  omega

/-- The window at `m = 9` has sites `1..18`, none with a prime factor above 17. -/
theorem no_big_prime_low {t p : ℕ} (ht : t ∈ Icc (9-8) (9+9)) (hp : p.Prime) (hpt : p ∣ t)
    (h17 : 17 < p) : False := by
  have hti := mem_Icc.mp ht
  have hle := Nat.le_of_dvd (by omega) hpt
  have h18 : p = 18 := by omega
  subst h18
  norm_num at hp

/-- For cutoffs k ≤ 2, a window m with m + 9 < N has no qualifying site with p^2 ≤ t. -/
theorem digit_of_lt {N k m : ℕ} (hk : k ≤ 2) (hm : m + 9 < N) :
    ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
      (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
      p ≤ 2 * (t/p % p) ∨ p ≤ 2 * (t/p/p) := by
  intro t ht p hp _ _ hcut _ hsq
  have hti := (mem_Icc.mp ht).2
  have hpk : p^k ≤ p^2 := Nat.pow_le_pow_right hp.pos hk
  exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hcut hpk) hsq) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  have hD : 10 ≤ 10 * (D1 + 1) * (D2 + 1) := by nlinarith
  have hD'' : D1 * D2 ≤ 10 * (D1 + 1) * (D2 + 1) := by nlinarith
  refine ⟨10 * (D1 + 1) * (D2 + 1), fun k hk => ?_⟩
  rcases Nat.lt_or_ge k 3 with hk2 | hk3
  · -- cutoffs k ≤ 2: only the last nine windows can fail
    refine ⟨10, fun N hN => ?_⟩
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    let G := T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
        p ≤ 2 * (t/p % p) ∨ p ≤ 2 * (t/p/p))
    change T.card ≤ (10 * (D1 + 1) * (D2 + 1)) * G.card
    have h9S : 9 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), le_refl 9,
      fun t ht p hp hpt h17 _ => (no_big_prime_low ht hp hpt h17).elim⟩
    have h9 : 9 ∈ T := mem_filter.mpr ⟨h9S,
      fun t ht p hp hpt h17 _ _ => (no_big_prime_low ht hp hpt h17).elim⟩
    have h := few_lost (N := N) T (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
        p ≤ 2 * (t/p % p) ∨ p ≤ 2 * (t/p/p))
      ((filter_subset _ _).trans (filter_subset _ _)) h9
      (fun t ht p hp hpt h17 _ _ _ => (no_big_prime_low ht hp hpt h17).elim)
      (fun m _ hm => digit_of_lt (by omega) hm)
    exact h.trans (Nat.mul_le_mul_right _ hD)
  · -- cutoffs k ≥ 3: chain `H1` and `H2`, then convert to the digit test
    obtain ⟨J1, hJ1⟩ := hD1 k hk3
    obtain ⟨J2, hJ2⟩ := hD2 k hk3
    refine ⟨max J1 J2, fun N hN => ?_⟩
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    let X := T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ∣ t → p^2 * (p+1) ≤ 2*t)
    let Y := X.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → ¬ p^2 ∣ t → p^2 ≤ t →
        2*t < p^2 * (p+1) → p^2 ≤ 2 * (t % p^2))
    let G := T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
        p ≤ 2 * (t/p % p) ∨ p ≤ 2 * (t/p/p))
    change T.card ≤ (10 * (D1 + 1) * (D2 + 1)) * G.card
    have h1 := hJ1 N (le_trans (le_max_left _ _) hN)
    change T.card ≤ D1 * X.card at h1
    have h2 := hJ2 N (le_trans (le_max_right _ _) hN)
    change X.card ≤ D2 * Y.card at h2
    have sub : Y ⊆ G := by
      intro m hm
      obtain ⟨hmX, hres⟩ := mem_filter.mp hm
      obtain ⟨hmT, hsqs⟩ := mem_filter.mp hmX
      refine mem_filter.mpr ⟨hmT, ?_⟩
      intro t ht p hp hpt h17 hcut hmax hsq
      by_cases hbig : p^2 * (p+1) ≤ 2*t
      · exact Or.inr (high_digit hp.pos hbig)
      · by_cases hdiv : p^2 ∣ t
        · exact absurd (hsqs t ht p hp hpt h17 hcut hmax hdiv) hbig
        · exact Or.inl (low_digit hp.pos hpt
            (hres t ht p hp hpt h17 hcut hmax hdiv hsq (not_le.mp hbig)))
    calc T.card ≤ D1 * X.card := h1
      _ ≤ D1 * (D2 * Y.card) := Nat.mul_le_mul_left D1 h2
      _ ≤ D1 * (D2 * G.card) :=
          Nat.mul_le_mul_left D1 (Nat.mul_le_mul_left D2 (card_le_card sub))
      _ = (D1 * D2) * G.card := by ring
      _ ≤ (10 * (D1 + 1) * (D2 + 1)) * G.card := Nat.mul_le_mul_right _ hD''

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1
