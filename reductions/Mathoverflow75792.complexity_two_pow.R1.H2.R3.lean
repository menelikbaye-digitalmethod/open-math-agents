import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1

/-!
The larger summand of a putative cheap expression can be taken to be a
nontrivial product. When that summand is itself a sum, transfer its smaller
child to the other side. A balanced split is too costly by the cubic bound,
so both new summands are strictly smaller than the old larger summand.
The resulting factorization test separates Mersenne numbers from offsets
of at least two. Costs count occurrences of one.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3

open Mathoverflow75792

def H1 : Prop :=
  ∀ n u v b c : ℕ, 3 ≤ n → 2 ≤ u → u ≤ v → 1 + u*v = 2^n →
    Reachable u b → Reachable v c → 2*n ≤ 1+b+c

def H2 : Prop :=
  ∀ n x u v a b c : ℕ, 3 ≤ n → 2 ≤ x → 2 ≤ u → u ≤ v →
    x + u*v = 2^n → 2*x < u*v → (x*(u*v))^3 ≤ 3^(2*n-1) →
    Reachable x a → Reachable u b → Reachable v c → 2*n ≤ a+b+c

-- The cubic bound follows the proof in the accepted H2.R1.H1 and
-- complexity_three_pow files of this project.
theorem cube_bound {m k : ℕ} (h : Reachable m k) : m^3 ≤ 3^k := by
  have one (y B : ℕ) (h : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  induction h with
  | one => decide
  | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
  | @add x y a b hx hy h1 h2 =>
    obtain ⟨x, a, rfl, rfl⟩ := hx.dec
    obtain ⟨y, b, rfl, rfl⟩ := hy.dec
    have := Nat.one_le_pow a 3 (by decide)
    have := Nat.one_le_pow b 3 (by decide)
    rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
    generalize 3 ^ a = A at *
    generalize 3 ^ b = B at *
    rcases x with _ | x
    · nlinarith [one y B h2]
    rcases y with _ | y
    · nlinarith [one _ A h1]
    nlinarith [Nat.mul_le_mul h1 h2, Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]

theorem density_gap {n : ℕ} (hn : 3 ≤ n) : 216 * 9^n < 64^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    omega

theorem descend {n : ℕ} (hn : 3 ≤ n) (h1 : H1) (h2 : H2) :
    ∀ y x a d : ℕ, x ≤ y → x+y = 2^n → Reachable x a → Reachable y d →
      a+d < 2*n → False := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x a d hxy hsum hx hy hcost
    have xpos : 0 < x := by obtain ⟨s,t,hs,ht⟩ := hx.dec; omega
    have apos : 0 < a := by obtain ⟨s,t,hs,ht⟩ := hx.dec; omega
    have hp : (x*y)^3 ≤ 3^(2*n-1) := by
      rw [mul_pow]
      calc
        _ ≤ 3^a * 3^d := Nat.mul_le_mul (cube_bound hx) (cube_bound hy)
        _ = _ := (pow_add 3 a d).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have unbalanced : 2*x < y := by
      by_contra! hbal
      have hs := Nat.mul_le_mul (show 2^n ≤ 3*x by omega) (show 2^n ≤ 2*y by omega)
      have hs' : (2^n)^2 ≤ 6*(x*y) := by nlinarith only [hs]
      have hc := Nat.pow_le_pow_left hs' 3
      have hl : ((2^n)^2)^3 = 64^n := by
        rw [← pow_mul, ← pow_mul, show (64 : ℕ) = 2^6 by decide, ← pow_mul]
        congr 1
        omega
      have hu : (6*(x*y))^3 = 216*(x*y)^3 := by ring
      have hnine : 3^(2*n-1) ≤ 9^n := by
        calc
          _ ≤ 3^(2*n) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = _ := by rw [pow_mul]; rfl
      rw [hl, hu] at hc
      have := density_gap hn
      omega
    obtain ⟨u, hu, v, hv, b, _, c, _, hbc, hb, hc, hroot⟩ :=
      (reachable_iff_of_two_le y d (by omega)).mp hy
    rcases hroot with hs | hm
    · have shift : ∀ p q s t : ℕ, p ≤ q → p+q=y → Reachable p s →
          Reachable q t → s+t=d → False := by
        intro p q s t hpq hsum' hps hqt hst
        have ppos : 0<p := by obtain ⟨i,j,hi,hj⟩ := hps.dec; omega
        by_cases horder : x+p ≤ q
        · exact ih q (by omega) (x+p) (a+s) t horder (by omega) (hx.add hps) hqt (by omega)
        · exact ih (x+p) (by omega) q t (a+s) (by omega) (by omega) hqt (hx.add hps) (by omega)
      rcases le_total u v with h | h
      · exact shift u v b c h hs hb hc hbc
      · exact shift v u c b h (by omega) hc hb (by omega)
    · have checkPair : ∀ p q s t : ℕ, p ≤ q → q < y → p*q=y → Reachable p s →
          Reachable q t → s+t=d → False := by
        intro p q s t horder hq hprod hps hqt hst
        have ppos : 0 < p := by obtain ⟨i,j,hi,hj⟩ := hps.dec; omega
        have p2 : 2 ≤ p := by
          by_contra! h
          have he : p = 1 := by omega
          simp [he] at hprod
          omega
        by_cases ho : x=1
        · have h := h1 n p q s t hn p2 horder (by omega) hps hqt
          omega
        · have h := h2 n x p q a s t hn (by omega) p2 horder (by omega)
            (by omega) (by simpa only [hprod] using hp) hx hps hqt
          omega
      rcases le_total u v with h | h
      · exact checkPair u v b c h hv hm hb hc hbc
      · exact checkPair v u c b h hu (by simpa [Nat.mul_comm] using hm) hc hb (by omega)

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn k hk hr
    by_cases hn3 : n < 3
    · have h := (cube_bound hr).trans (Nat.pow_le_pow_right (by decide : 0 < 3) (show k ≤ 2*n-1 by omega))
      interval_cases n <;> norm_num at *
    have hpow : 2 ≤ 2^n := by
      calc
        2 = 2^1 := by decide
        _ ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    obtain ⟨u, hu, v, hv, b, _, c, _, hbc, hb, hc, hs | hm⟩ :=
      (reachable_iff_of_two_le _ _ hpow).mp hr
    · rcases le_total u v with h | h
      · exact descend (n := n) (by omega) h1 h2 v u b c h hs hb hc (by omega)
      · exact descend (n := n) (by omega) h1 h2 u v c b h (by omega) hc hb (by omega)
    · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hm)
      have hv' : v = 2^(n-i) := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i)
        rw [hm, ← pow_add]
        congr 1
        omega
      subst hv'
      have hin := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu
      have il : 0 < i := by
        by_contra h
        have he : n-i=n := by omega
        rw [he] at hv
        exact (lt_irrefl _ hv)
      have lb : 2*i ≤ b := by
        by_contra! h
        exact ih i hin il b h hb
      have lc : 2*(n-i) ≤ c := by
        by_contra! h
        exact ih (n-i) (by omega) (by omega) c h hc
      omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3
