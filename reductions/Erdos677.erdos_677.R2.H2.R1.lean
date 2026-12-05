import OMAReductions.R_Erdos677_erdos_677_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1 of step Erdos677.erdos_677.R2.H2
-- Credit: @Valentinhse

/-!
Erdős 677, windows of length at least 5 (step H2 of reduction R2), with the case k = 5 turned into
explicit polynomial equations.

For a window `n+1, …, n+5` with centre `y = n + 3`, its lcm `L` satisfies `R(y) · L = (n+1)⋯(n+5)`, where
`R(y) = 2^e · 3^c` with `e = 1` (y odd), `e = 3` (y ≡ 2 mod 4), `e = 2` (y ≡ 0 mod 4), and `c = 0` iff `3 ∣ y`
(lemma `window5`). Proof: `L = lcm(L₄, n+5)` with the parent's 4-window formula `2 gcd(n+1,3) L₄ = P₄`,
`2 gcd(n+1,3) gcd(L₄, n+5) = gcd(P₄, 2 gcd(n+1,3)(n+5))`, which divides 144 because
`P₄ = (n+5)(n³+5n²+10n) + 24`; so it depends only on `n mod 144`, checked by `decide` (lemma `table`).

* H1 (k = 5): `R(n+3) · P(m) ≠ R(m+3) · P(n)` for `m ≥ n + 5`, with `P` the product of the window. These are
  the seven curves `s f(X) = r f(Y)`, `f(z) = z(z²-1)(z²-4)`, `r/s ∈ {4/3, 3/2, 2, 3, 4, 6, 12}`, of genus 6.
  Not proved here. Evidence (not used): no solution with `m < 10^6019` (continued fractions of `(r/s)^(1/5)`
  with Worley's theorem, plus a direct search to `2·10^7`).
* H2: windows of length at least 6.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1

/-- Length 5, as explicit polynomial equations (see the module docstring). -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m →
    (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) * (if (n + 3) % 3 = 0 then 1 else 3) *
        ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
      (if (m + 3) % 2 = 1 then 2 else if (m + 3) % 4 = 2 then 8 else 4) * (if (m + 3) % 3 = 0 then 1 else 3) *
        ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Lengths at least 6. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 6 ≤ k → m ≥ n + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

lemma gcd_eq_of_dvd_mod (x y M : ℕ) (h : Nat.gcd x y ∣ M) :
    Nat.gcd x y = Nat.gcd (x % M) (Nat.gcd (y % M) M) := by
  have e1 : Nat.gcd x y = Nat.gcd x (Nat.gcd y M) := by
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left h]
  have e2 : Nat.gcd y M = Nat.gcd (y % M) M := by
    rw [Nat.gcd_comm, Nat.gcd_rec M y, Nat.gcd_comm]
  set s := Nat.gcd (y % M) M with hs
  have hsM : s ∣ M := Nat.gcd_dvd_right _ _
  rw [e1, e2]
  rw [Nat.gcd_comm x s, Nat.gcd_rec s x, Nat.gcd_comm (x % M) s, Nat.gcd_rec s (x % M),
    Nat.mod_mod_of_dvd x hsM]

lemma P4_mod (n : ℕ) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) % 144 =
      (n % 144 + 1) * (n % 144 + 2) * (n % 144 + 3) * (n % 144 + 4) % 144 := by
  have h : n ≡ n % 144 [MOD 144] := (Nat.mod_modEq n 144).symm
  exact ((((h.add_right 1).mul (h.add_right 2)).mul (h.add_right 3)).mul (h.add_right 4))

lemma Q_mod (n : ℕ) :
    2 * Nat.gcd (n + 1) 3 * (n + 5) % 144 = 2 * Nat.gcd (n % 144 + 1) 3 * (n % 144 + 5) % 144 := by
  have h : n ≡ n % 144 [MOD 144] := (Nat.mod_modEq n 144).symm
  have hg : Nat.gcd (n + 1) 3 = Nat.gcd (n % 144 + 1) 3 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 3, Nat.gcd_comm (n % 144 + 1), Nat.gcd_rec 3]
    congr 1; omega
  rw [hg]
  exact (h.add_right 5).mul_left _

/-- The residue table: checked for every `r < 144`. -/
lemma table : ∀ r < 144,
    Nat.gcd ((r + 1) * (r + 2) * (r + 3) * (r + 4) % 144)
        (Nat.gcd (2 * Nat.gcd (r + 1) 3 * (r + 5) % 144) 144) =
      (if (r + 3) % 2 = 1 then 2 else if (r + 3) % 4 = 2 then 8 else 4) *
        (if (r + 3) % 3 = 0 then 1 else 3) := by
  decide

lemma R_mod (n : ℕ) :
    (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) * (if (n + 3) % 3 = 0 then 1 else 3) =
    (if (n % 144 + 3) % 2 = 1 then 2 else if (n % 144 + 3) % 4 = 2 then 8 else 4) *
      (if (n % 144 + 3) % 3 = 0 then 1 else 3) := by
  have h2 : (n + 3) % 2 = (n % 144 + 3) % 2 := by omega
  have h4 : (n + 3) % 4 = (n % 144 + 3) % 4 := by omega
  have h3 : (n + 3) % 3 = (n % 144 + 3) % 3 := by omega
  rw [h2, h4, h3]

/-- The 5-window formula: `R(n+3) · lcm(n+1, …, n+5) = (n+1)⋯(n+5)`. -/
lemma window5 (n : ℕ) :
    (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) * (if (n + 3) % 3 = 0 then 1 else 3) *
      Nat.lcm (Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (n + 4)))) (n + 5) =
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) := by
  set L4 := Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (n + 4))) with hL4
  set g3 := Nat.gcd (n + 1) 3 with hg3
  have W4 := OMA.R_Erdos677_erdos_677_R2.window_formula n
  rw [← hL4, ← hg3] at W4
  set P4 := (n + 1) * (n + 2) * (n + 3) * (n + 4) with hP4
  -- G = gcd(P4, 2 g3 (n+5)) = 2 g3 gcd(L4, n+5)
  have hG : 2 * g3 * Nat.gcd L4 (n + 5) = Nat.gcd P4 (2 * g3 * (n + 5)) := by
    rw [← Nat.gcd_mul_left, W4]
  -- G divides 144
  have hg3d : g3 ∣ 3 := Nat.gcd_dvd_right _ _
  have hdiv : Nat.gcd P4 (2 * g3 * (n + 5)) ∣ 144 := by
    have hP : P4 = (n + 5) * (n ^ 3 + 5 * n ^ 2 + 10 * n) + 24 := by rw [hP4]; ring
    have a1 : Nat.gcd P4 (2 * g3 * (n + 5)) ∣ 2 * g3 * P4 :=
      Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) _
    have a2 : Nat.gcd P4 (2 * g3 * (n + 5)) ∣ 2 * g3 * (n + 5) * (n ^ 3 + 5 * n ^ 2 + 10 * n) :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have e : 2 * g3 * P4 = 2 * g3 * (n + 5) * (n ^ 3 + 5 * n ^ 2 + 10 * n) + 2 * g3 * 24 := by
      rw [hP]; ring
    rw [e] at a1
    have a3 : Nat.gcd P4 (2 * g3 * (n + 5)) ∣ 2 * g3 * 24 := (Nat.dvd_add_right a2).mp a1
    obtain ⟨t, ht⟩ := hg3d
    exact a3.trans ⟨t, by rw [show (144 : ℕ) = 2 * 24 * 3 by norm_num, ht]; ring⟩
  have hG' : Nat.gcd P4 (2 * g3 * (n + 5)) =
      (if (n + 3) % 2 = 1 then 2 else if (n + 3) % 4 = 2 then 8 else 4) *
        (if (n + 3) % 3 = 0 then 1 else 3) := by
    rw [gcd_eq_of_dvd_mod _ _ _ hdiv, hP4, hg3, P4_mod, Q_mod, R_mod]
    exact table (n % 144) (Nat.mod_lt _ (by norm_num))
  rw [← hG', ← hG]
  have hgl := Nat.gcd_mul_lcm L4 (n + 5)
  calc 2 * g3 * Nat.gcd L4 (n + 5) * Nat.lcm L4 (n + 5)
      = 2 * g3 * (Nat.gcd L4 (n + 5) * Nat.lcm L4 (n + 5)) := by ring
    _ = 2 * g3 * L4 * (n + 5) := by rw [hgl]; ring
    _ = P4 * (n + 5) := by rw [W4]
    _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) := by rw [hP4]


lemma lcmInterval_five (n : ℕ) :
    Finset.lcmInterval n 5 = Nat.lcm (Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (n + 4)))) (n + 5) := by
  have hs : Finset.Ioc n (n + 5) = {n + 1, n + 2, n + 3, n + 4, n + 5} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id, normalize_eq]
  rw [Nat.lcm_assoc, Nat.lcm_assoc, Nat.lcm_assoc]
  rfl

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2.H2 := by
  intro h1 h2 m n k hk hm heq
  rcases (show k = 5 ∨ 6 ≤ k by omega) with rfl | h6
  · rw [lcmInterval_five, lcmInterval_five] at heq
    have wm := window5 m
    have wn := window5 n
    rw [heq] at wm
    apply h1 m n hm
    rw [← wm, ← wn]
    ring
  · exact h2 m n k h6 hm heq

end OMA.R_Erdos677_erdos_677_R2_H2_R1
