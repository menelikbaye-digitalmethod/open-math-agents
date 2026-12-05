import FormalConjectures.Mathoverflow.«75792»

/-! Split a first saving into addition of two even values or addition of two odd product values. -/

-- Credit: @perturbedmuffin

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2

open Mathoverflow75792

/-- The finite search through exponent 126 reported by He, arXiv:2308.10301v2, Appendix A.1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 126 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

/-- A saving from two even summands would require at least three ones of combined
discount from doubling, compared with doubling both summands by multiplication. -/
def H2 : Prop :=
  ∀ n u v a b : ℕ, 126 < n → u + v = 2 ^ (n - 1) →
    Reachable (2 * u) a → Reachable (2 * v) b → a + b < 2 * n →
    a + b + 3 ≤ complexity u + complexity v + 4 → False

/-- The odd summands are units or can each be produced by a nontrivial product
at the specified budget. -/
def H3 : Prop :=
  ∀ n x y a b : ℕ, 126 < n → x + y = 2 ^ n → x % 2 = 1 → y % 2 = 1 →
    Reachable x a → Reachable y b → a + b < 2 * n →
    (x = 1 ∨ ∃ u v c d : ℕ, u < x ∧ v < x ∧ u * v = x ∧ c + d = a ∧
      Reachable u c ∧ Reachable v d) →
    (y = 1 ∨ ∃ u v c d : ℕ, u < y ∧ v < y ∧ u * v = y ∧ c + d = b ∧
      Reachable u c ∧ Reachable v d) → False

private theorem oddProduct {n x y a b : ℕ}
    (noEven : ∀ z w c d : ℕ, z + w = 2 ^ n → z % 2 = 0 → w % 2 = 0 →
      Reachable z c → Reachable w d → c + d < 2 * n → False)
    (hsum : x + y = 2 ^ n) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hrx : Reachable x a) (hry : Reachable y b) (hc : a + b < 2 * n) :
    x = 1 ∨ ∃ u v c d : ℕ, u < x ∧ v < x ∧ u * v = x ∧ c + d = a ∧
      Reachable u c ∧ Reachable v d := by
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  obtain ⟨u, hu, v, hv, c, _, d, _, hab, hru, hrv, hOp⟩ :=
    (reachable_iff_of_two_le x a (by omega)).mp hrx
  rcases hOp with hAdd | hMul
  · exfalso
    by_cases hEven : u % 2 = 0
    · exact noEven u (v + y) c (d + b) (by omega) hEven (by omega)
        hru (hrv.add hry) (by omega)
    · exact noEven v (u + y) d (c + b) (by omega) (by omega) (by omega)
        hrv (hru.add hry) (by omega)
  · exact Or.inr ⟨u, v, c, d, hu, hv, hMul, hab, hru, hrv⟩

theorem main : H1 → H2 → H3 → type_of% @Mathoverflow75792.complexity_two_pow := by
  intro hFinite hEven hOdd
  have noCheap (n : ℕ) : 0 < n → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn k hk hr
      by_cases hSmall : n ≤ 126
      · exact hFinite n hn hSmall k hk hr
      have hLarge : 126 < n := by omega
      have hPower : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hTwo : 2 ≤ (2 : ℕ) ^ n := by
        calc
          2 = 2 ^ (1 : ℕ) := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      have noEven (x y a b : ℕ) (hxy : x + y = 2 ^ n) (hx : x % 2 = 0) (hy : y % 2 = 0)
          (hrx : Reachable x a) (hry : Reachable y b) (hCost : a + b < 2 * n) : False := by
        let u := x / 2
        let v := y / 2
        have hxu : 2 * u = x := by dsimp [u]; omega
        have hyv : 2 * v = y := by dsimp [v]; omega
        have hu : 0 < u := by
          obtain ⟨x', _, hx', _⟩ := hrx.dec
          omega
        have hv : 0 < v := by
          obtain ⟨y', _, hy', _⟩ := hry.dec
          omega
        have huv : u + v = 2 ^ (n - 1) := by omega
        have hSum := (Reachable.complexity hu).add (Reachable.complexity hv)
        rw [huv] at hSum
        have hlower : 2 * (n - 1) ≤ complexity u + complexity v := by
          by_contra! h
          exact ih (n - 1) (by omega) (by omega) _ h hSum
        exact hEven n u v a b hLarge huv (hxu ▸ hrx) (hyv ▸ hry) hCost (by omega)
      obtain ⟨x, hx, y, hy, a, _, b, _, hBudget, hrx, hry, hOp⟩ :=
        (reachable_iff_of_two_le _ _ hTwo).mp hr
      rcases hOp with hSum | hMul
      · have hParity : ((2 : ℕ) ^ n) % 2 = 0 := by rw [hPower]; omega
        by_cases hxEven : x % 2 = 0
        · exact noEven x y a b hSum hxEven (by omega) hrx hry (by omega)
        have hxOdd : x % 2 = 1 := by omega
        have hyOdd : y % 2 = 1 := by omega
        exact hOdd n x y a b hLarge hSum hxOdd hyOdd hrx hry (by omega)
          (oddProduct noEven hSum hxOdd hyOdd hrx hry (by omega))
          (oddProduct noEven (by omega) hyOdd hxOdd hry hrx (by omega))
      · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hMul)
        have hyEq : y = 2 ^ (n - i) := by
          apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ i)
          rw [hMul, ← pow_add]
          congr 1
          omega
        have hiLt : i < n := by
          by_contra! h
          have hEq : i = n := by omega
          exact (lt_irrefl _) (hEq ▸ hx)
        have hiPos : 0 < i := by
          by_contra! h
          have hEq : i = 0 := by omega
          rw [hEq, pow_zero, one_mul] at hMul
          exact (lt_irrefl _) (hMul ▸ hy)
        have hLeft : 2 * i ≤ a := by
          by_contra! h
          exact ih i hiLt hiPos a h hrx
        have hRight : 2 * (n - i) ≤ b := by
          by_contra! h
          exact ih (n - i) (by omega) (by omega) b h (hyEq ▸ hry)
        omega
  intro n hn
  exact Reachable.complexity_eq (Reachable.pow 2 n (by decide) hn) (noCheap n hn)

end OMA.R_Mathoverflow75792_complexity_two_pow_R2
