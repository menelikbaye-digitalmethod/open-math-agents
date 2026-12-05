import OMAReductions.R_oeis_a121571_R1_H1_R1

namespace OMA.A121571Search

open Finset

def L : List Nat := [761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]

/-- Binary search for a fourth root, with fuel, written with the recursor for cheap kernel evaluation. -/
noncomputable def bs (f : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun lo _ t => Nat.beq (lo ^ 4) t)
    (fun _ ih lo hi t =>
      cond (Nat.ble (((lo + hi) / 2) ^ 4) t) (ih ((lo + hi) / 2) hi t) (ih lo ((lo + hi) / 2) t)) f

noncomputable def isQ (t : Nat) : Bool := bs 10 0 1024 t

/-- Returns `true` whenever some `k`-element subset of `l` has fourth powers summing to `t`
(for a strictly decreasing list). -/
noncomputable def ex (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun k t => cond (Nat.beq k 0) (Nat.beq t 0) (cond (Nat.beq k 1) (isQ t) false))
    (fun p _ ih k t =>
      cond (Nat.beq k 0) (Nat.beq t 0) (cond (Nat.beq k 1) (isQ t)
        (cond (Nat.blt (k * p ^ 4) t) false
          (cond (Nat.ble (p ^ 4) t) (ih (k - 1) (t - p ^ 4)) false || ih k t)))) l

theorem ex_cons (p : ℕ) (r : List ℕ) (k t : ℕ) : ex (p :: r) k t =
    cond (Nat.beq k 0) (Nat.beq t 0) (cond (Nat.beq k 1) (isQ t)
      (cond (Nat.blt (k * p ^ 4) t) false
        (cond (Nat.ble (p ^ 4) t) (ex r (k - 1) (t - p ^ 4)) false || ex r k t))) := rfl

theorem ex_zero (l : List ℕ) : ex l 0 0 = true := by cases l <;> rfl

theorem ex_one (l : List ℕ) (t : ℕ) : ex l 1 t = isQ t := by cases l <;> rfl

theorem sound : ∀ (l : List ℕ), l.Pairwise (· > ·) → (∀ x ∈ l, isQ (x ^ 4) = true) →
    ∀ S : Finset ℕ, (∀ x ∈ S, x ∈ l) → ex l S.card (∑ p ∈ S, p ^ 4) = true := by
  intro l hpw hq S hS
  match hc : S.card with
  | 0 =>
    rw [Finset.card_eq_zero] at hc
    subst hc
    simpa using ex_zero l
  | 1 =>
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simpa [ex_one] using hq a (hS a (by simp))
  | k + 2 =>
    induction l generalizing S k with
    | nil =>
      have : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; simpa using hS x hx
      subst this
      simp at hc
    | cons p r ih =>
      rw [List.pairwise_cons] at hpw
      have hle : ∀ x ∈ S, x ^ 4 ≤ p ^ 4 := by
        intro x hx
        rcases List.mem_cons.mp (hS x hx) with h | h
        · rw [h]
        · exact Nat.pow_le_pow_left (le_of_lt (hpw.1 x h)) 4
      have hbound : (∑ x ∈ S, x ^ 4) ≤ (k + 2) * p ^ 4 := by
        have := Finset.sum_le_card_nsmul S (fun x => x ^ 4) (p ^ 4) hle
        rw [hc, smul_eq_mul] at this
        exact this
      have hq' : ∀ x ∈ r, isQ (x ^ 4) = true := fun x hx => hq x (List.mem_cons_of_mem _ hx)
      have hblt : Nat.blt ((k + 2) * p ^ 4) (∑ x ∈ S, x ^ 4) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      rw [ex_cons, hblt]
      simp only [show Nat.beq (k + 2) 0 = false from rfl, show Nat.beq (k + 2) 1 = false from rfl,
        cond_false]
      by_cases hp : p ∈ S
      · have hsum := Finset.sum_erase_add S (fun x => x ^ 4) hp
        have hcard : (S.erase p).card = k + 1 := by
          rw [Finset.card_erase_of_mem hp, hc]; rfl
        have hsub : ∀ x ∈ S.erase p, x ∈ r := by
          intro x hx
          obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
          rcases List.mem_cons.mp (hS x hx) with h | h
          · exact absurd h hne
          · exact h
        have hrec : ex r (k + 1) (∑ x ∈ S.erase p, x ^ 4) = true := by
          match k with
          | 0 =>
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
            rw [ha] at hsub ⊢
            simpa [ex_one] using hq' a (hsub a (by simp))
          | j + 1 => exact ih hpw.2 hq' (S.erase p) hsub j hcard
        have e : (∑ x ∈ S, x ^ 4) - p ^ 4 = ∑ x ∈ S.erase p, x ^ 4 := by omega
        have hble : Nat.ble (p ^ 4) (∑ x ∈ S, x ^ 4) = true := by
          rw [Nat.ble_eq]; omega
        rw [hble, cond_true, show k + 2 - 1 = k + 1 from rfl, e, hrec, Bool.true_or]
      · have hsub : ∀ x ∈ S, x ∈ r := by
          intro x hx
          rcases List.mem_cons.mp (hS x hx) with h | h
          · exact absurd (h ▸ hx) hp
          · exact h
        rw [ih hpw.2 hq' S hsub k hc, Bool.or_true]

theorem step (p : ℕ) (r : List ℕ) (t : ℕ) (h1 : ex r 5 (t - p ^ 4) = false)
    (h2 : ex r 6 t = false) : ex (p :: r) 6 t = false := by
  rw [ex_cons, h2, Bool.or_false]
  cases Nat.blt (6 * p ^ 4) t <;> cases Nat.ble (p ^ 4) t <;> simp [h1]

theorem b0 : ex (L.drop 1) 5 (340250525046 - 761 ^ 4) = false := by decide +kernel

theorem b1 : ex (L.drop 2) 5 (340250525046 - 757 ^ 4) = false := by decide +kernel

theorem b2 : ex (L.drop 3) 5 (340250525046 - 751 ^ 4) = false := by decide +kernel

theorem b3 : ex (L.drop 4) 5 (340250525046 - 743 ^ 4) = false := by decide +kernel

theorem b4 : ex (L.drop 5) 5 (340250525046 - 739 ^ 4) = false := by decide +kernel

theorem b5 : ex (L.drop 6) 5 (340250525046 - 733 ^ 4) = false := by decide +kernel

theorem b6 : ex (L.drop 7) 5 (340250525046 - 727 ^ 4) = false := by decide +kernel

theorem b7 : ex (L.drop 8) 5 (340250525046 - 719 ^ 4) = false := by decide +kernel

theorem b8 : ex (L.drop 9) 5 (340250525046 - 709 ^ 4) = false := by decide +kernel

theorem b9 : ex (L.drop 10) 5 (340250525046 - 701 ^ 4) = false := by decide +kernel

theorem b10 : ex (L.drop 11) 5 (340250525046 - 691 ^ 4) = false := by decide +kernel

theorem b11 : ex (L.drop 12) 5 (340250525046 - 683 ^ 4) = false := by decide +kernel

theorem b12 : ex (L.drop 13) 5 (340250525046 - 677 ^ 4) = false := by decide +kernel

theorem b13 : ex (L.drop 14) 5 (340250525046 - 673 ^ 4) = false := by decide +kernel

theorem b14 : ex (L.drop 15) 5 (340250525046 - 661 ^ 4) = false := by decide +kernel

theorem b15 : ex (L.drop 16) 5 (340250525046 - 659 ^ 4) = false := by decide +kernel

theorem b16 : ex (L.drop 17) 5 (340250525046 - 653 ^ 4) = false := by decide +kernel

theorem b17 : ex (L.drop 18) 5 (340250525046 - 647 ^ 4) = false := by decide +kernel

theorem b18 : ex (L.drop 19) 5 (340250525046 - 643 ^ 4) = false := by decide +kernel

theorem b19 : ex (L.drop 20) 5 (340250525046 - 641 ^ 4) = false := by decide +kernel

theorem b20 : ex (L.drop 21) 5 (340250525046 - 631 ^ 4) = false := by decide +kernel

theorem b21 : ex (L.drop 22) 5 (340250525046 - 619 ^ 4) = false := by decide +kernel

theorem b22 : ex (L.drop 23) 5 (340250525046 - 617 ^ 4) = false := by decide +kernel

theorem b23 : ex (L.drop 24) 5 (340250525046 - 613 ^ 4) = false := by decide +kernel

theorem b24 : ex (L.drop 25) 5 (340250525046 - 607 ^ 4) = false := by decide +kernel

theorem b25 : ex (L.drop 26) 5 (340250525046 - 601 ^ 4) = false := by decide +kernel

theorem b26 : ex (L.drop 27) 5 (340250525046 - 599 ^ 4) = false := by decide +kernel

theorem b27 : ex (L.drop 28) 5 (340250525046 - 593 ^ 4) = false := by decide +kernel

theorem b28 : ex (L.drop 29) 5 (340250525046 - 587 ^ 4) = false := by decide +kernel

theorem b29 : ex (L.drop 30) 5 (340250525046 - 577 ^ 4) = false := by decide +kernel

theorem b30 : ex (L.drop 31) 5 (340250525046 - 571 ^ 4) = false := by decide +kernel

theorem b31 : ex (L.drop 32) 5 (340250525046 - 569 ^ 4) = false := by decide +kernel

theorem b32 : ex (L.drop 33) 5 (340250525046 - 563 ^ 4) = false := by decide +kernel

theorem b33 : ex (L.drop 34) 5 (340250525046 - 557 ^ 4) = false := by decide +kernel

theorem b34 : ex (L.drop 35) 5 (340250525046 - 547 ^ 4) = false := by decide +kernel

theorem b35 : ex (L.drop 36) 5 (340250525046 - 541 ^ 4) = false := by decide +kernel

theorem b36 : ex (L.drop 37) 5 (340250525046 - 523 ^ 4) = false := by decide +kernel

theorem b37 : ex (L.drop 38) 5 (340250525046 - 521 ^ 4) = false := by decide +kernel

theorem b38 : ex (L.drop 39) 5 (340250525046 - 509 ^ 4) = false := by decide +kernel

theorem b39 : ex (L.drop 40) 5 (340250525046 - 503 ^ 4) = false := by decide +kernel

theorem b40 : ex (L.drop 41) 5 (340250525046 - 499 ^ 4) = false := by decide +kernel

theorem b41 : ex (L.drop 42) 5 (340250525046 - 491 ^ 4) = false := by decide +kernel

theorem b42 : ex (L.drop 43) 5 (340250525046 - 487 ^ 4) = false := by decide +kernel

theorem b43 : ex (L.drop 44) 5 (340250525046 - 479 ^ 4) = false := by decide +kernel

theorem b44 : ex (L.drop 45) 5 (340250525046 - 467 ^ 4) = false := by decide +kernel

theorem c45 : ex (L.drop 45) 6 340250525046 = false := by decide +kernel

theorem c44 : ex (L.drop 44) 6 340250525046 = false := by
  rw [show L.drop 44 = 467 :: L.drop 45 from rfl]
  exact step 467 _ _ b44 c45

theorem c43 : ex (L.drop 43) 6 340250525046 = false := by
  rw [show L.drop 43 = 479 :: L.drop 44 from rfl]
  exact step 479 _ _ b43 c44

theorem c42 : ex (L.drop 42) 6 340250525046 = false := by
  rw [show L.drop 42 = 487 :: L.drop 43 from rfl]
  exact step 487 _ _ b42 c43

theorem c41 : ex (L.drop 41) 6 340250525046 = false := by
  rw [show L.drop 41 = 491 :: L.drop 42 from rfl]
  exact step 491 _ _ b41 c42

theorem c40 : ex (L.drop 40) 6 340250525046 = false := by
  rw [show L.drop 40 = 499 :: L.drop 41 from rfl]
  exact step 499 _ _ b40 c41

theorem c39 : ex (L.drop 39) 6 340250525046 = false := by
  rw [show L.drop 39 = 503 :: L.drop 40 from rfl]
  exact step 503 _ _ b39 c40

theorem c38 : ex (L.drop 38) 6 340250525046 = false := by
  rw [show L.drop 38 = 509 :: L.drop 39 from rfl]
  exact step 509 _ _ b38 c39

theorem c37 : ex (L.drop 37) 6 340250525046 = false := by
  rw [show L.drop 37 = 521 :: L.drop 38 from rfl]
  exact step 521 _ _ b37 c38

theorem c36 : ex (L.drop 36) 6 340250525046 = false := by
  rw [show L.drop 36 = 523 :: L.drop 37 from rfl]
  exact step 523 _ _ b36 c37

theorem c35 : ex (L.drop 35) 6 340250525046 = false := by
  rw [show L.drop 35 = 541 :: L.drop 36 from rfl]
  exact step 541 _ _ b35 c36

theorem c34 : ex (L.drop 34) 6 340250525046 = false := by
  rw [show L.drop 34 = 547 :: L.drop 35 from rfl]
  exact step 547 _ _ b34 c35

theorem c33 : ex (L.drop 33) 6 340250525046 = false := by
  rw [show L.drop 33 = 557 :: L.drop 34 from rfl]
  exact step 557 _ _ b33 c34

theorem c32 : ex (L.drop 32) 6 340250525046 = false := by
  rw [show L.drop 32 = 563 :: L.drop 33 from rfl]
  exact step 563 _ _ b32 c33

theorem c31 : ex (L.drop 31) 6 340250525046 = false := by
  rw [show L.drop 31 = 569 :: L.drop 32 from rfl]
  exact step 569 _ _ b31 c32

theorem c30 : ex (L.drop 30) 6 340250525046 = false := by
  rw [show L.drop 30 = 571 :: L.drop 31 from rfl]
  exact step 571 _ _ b30 c31

theorem c29 : ex (L.drop 29) 6 340250525046 = false := by
  rw [show L.drop 29 = 577 :: L.drop 30 from rfl]
  exact step 577 _ _ b29 c30

theorem c28 : ex (L.drop 28) 6 340250525046 = false := by
  rw [show L.drop 28 = 587 :: L.drop 29 from rfl]
  exact step 587 _ _ b28 c29

theorem c27 : ex (L.drop 27) 6 340250525046 = false := by
  rw [show L.drop 27 = 593 :: L.drop 28 from rfl]
  exact step 593 _ _ b27 c28

theorem c26 : ex (L.drop 26) 6 340250525046 = false := by
  rw [show L.drop 26 = 599 :: L.drop 27 from rfl]
  exact step 599 _ _ b26 c27

theorem c25 : ex (L.drop 25) 6 340250525046 = false := by
  rw [show L.drop 25 = 601 :: L.drop 26 from rfl]
  exact step 601 _ _ b25 c26

theorem c24 : ex (L.drop 24) 6 340250525046 = false := by
  rw [show L.drop 24 = 607 :: L.drop 25 from rfl]
  exact step 607 _ _ b24 c25

theorem c23 : ex (L.drop 23) 6 340250525046 = false := by
  rw [show L.drop 23 = 613 :: L.drop 24 from rfl]
  exact step 613 _ _ b23 c24

theorem c22 : ex (L.drop 22) 6 340250525046 = false := by
  rw [show L.drop 22 = 617 :: L.drop 23 from rfl]
  exact step 617 _ _ b22 c23

theorem c21 : ex (L.drop 21) 6 340250525046 = false := by
  rw [show L.drop 21 = 619 :: L.drop 22 from rfl]
  exact step 619 _ _ b21 c22

theorem c20 : ex (L.drop 20) 6 340250525046 = false := by
  rw [show L.drop 20 = 631 :: L.drop 21 from rfl]
  exact step 631 _ _ b20 c21

theorem c19 : ex (L.drop 19) 6 340250525046 = false := by
  rw [show L.drop 19 = 641 :: L.drop 20 from rfl]
  exact step 641 _ _ b19 c20

theorem c18 : ex (L.drop 18) 6 340250525046 = false := by
  rw [show L.drop 18 = 643 :: L.drop 19 from rfl]
  exact step 643 _ _ b18 c19

theorem c17 : ex (L.drop 17) 6 340250525046 = false := by
  rw [show L.drop 17 = 647 :: L.drop 18 from rfl]
  exact step 647 _ _ b17 c18

theorem c16 : ex (L.drop 16) 6 340250525046 = false := by
  rw [show L.drop 16 = 653 :: L.drop 17 from rfl]
  exact step 653 _ _ b16 c17

theorem c15 : ex (L.drop 15) 6 340250525046 = false := by
  rw [show L.drop 15 = 659 :: L.drop 16 from rfl]
  exact step 659 _ _ b15 c16

theorem c14 : ex (L.drop 14) 6 340250525046 = false := by
  rw [show L.drop 14 = 661 :: L.drop 15 from rfl]
  exact step 661 _ _ b14 c15

theorem c13 : ex (L.drop 13) 6 340250525046 = false := by
  rw [show L.drop 13 = 673 :: L.drop 14 from rfl]
  exact step 673 _ _ b13 c14

theorem c12 : ex (L.drop 12) 6 340250525046 = false := by
  rw [show L.drop 12 = 677 :: L.drop 13 from rfl]
  exact step 677 _ _ b12 c13

theorem c11 : ex (L.drop 11) 6 340250525046 = false := by
  rw [show L.drop 11 = 683 :: L.drop 12 from rfl]
  exact step 683 _ _ b11 c12

theorem c10 : ex (L.drop 10) 6 340250525046 = false := by
  rw [show L.drop 10 = 691 :: L.drop 11 from rfl]
  exact step 691 _ _ b10 c11

theorem c9 : ex (L.drop 9) 6 340250525046 = false := by
  rw [show L.drop 9 = 701 :: L.drop 10 from rfl]
  exact step 701 _ _ b9 c10

theorem c8 : ex (L.drop 8) 6 340250525046 = false := by
  rw [show L.drop 8 = 709 :: L.drop 9 from rfl]
  exact step 709 _ _ b8 c9

theorem c7 : ex (L.drop 7) 6 340250525046 = false := by
  rw [show L.drop 7 = 719 :: L.drop 8 from rfl]
  exact step 719 _ _ b7 c8

theorem c6 : ex (L.drop 6) 6 340250525046 = false := by
  rw [show L.drop 6 = 727 :: L.drop 7 from rfl]
  exact step 727 _ _ b6 c7

theorem c5 : ex (L.drop 5) 6 340250525046 = false := by
  rw [show L.drop 5 = 733 :: L.drop 6 from rfl]
  exact step 733 _ _ b5 c6

theorem c4 : ex (L.drop 4) 6 340250525046 = false := by
  rw [show L.drop 4 = 739 :: L.drop 5 from rfl]
  exact step 739 _ _ b4 c5

theorem c3 : ex (L.drop 3) 6 340250525046 = false := by
  rw [show L.drop 3 = 743 :: L.drop 4 from rfl]
  exact step 743 _ _ b3 c4

theorem c2 : ex (L.drop 2) 6 340250525046 = false := by
  rw [show L.drop 2 = 751 :: L.drop 3 from rfl]
  exact step 751 _ _ b2 c3

theorem c1 : ex (L.drop 1) 6 340250525046 = false := by
  rw [show L.drop 1 = 757 :: L.drop 2 from rfl]
  exact step 757 _ _ b1 c2

theorem c0 : ex (L.drop 0) 6 340250525046 = false := by
  rw [show L.drop 0 = 761 :: L.drop 1 from rfl]
  exact step 761 _ _ b0 c1

theorem pwL : L.Pairwise (· > ·) := by decide +kernel

theorem isQ_ok : ∀ q ∈ L, isQ (q ^ 4) = true := by decide +kernel

theorem memL : ∀ x < 764, 7 ≤ x → x ∉ L → ∃ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23], d < x ∧ x % d = 0 := by
  decide +kernel

end OMA.A121571Search

open OMA.A121571Search in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H1_R1.H1 := by
  intro S hc hS hsum
  have hsub : ∀ x ∈ S, x ∈ L := by
    intro x hx
    obtain ⟨hp, h7, h763⟩ := hS x hx
    by_contra hn
    obtain ⟨d, hd, hdx, hmod⟩ := memL x (by omega) h7 hn
    have hd2 : 2 ≤ d := by simp at hd; omega
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  have h := sound L pwL isQ_ok S hsub
  rw [hc, hsum, show L = L.drop 0 from rfl, c0] at h
  exact absurd h (by simp)
