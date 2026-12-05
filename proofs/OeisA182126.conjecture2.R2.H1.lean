import OMAReductions.R_OeisA182126_conjecture2_R2
import Mathlib

/-!
# Step `OeisA182126.conjecture2.R2.H1`: prime triples up to 10000

For consecutive primes `p < q < r` with `311 ≤ r ≤ 10000` (that is `k > 60`) the kernel checks
`(r - p) (r - q) < r`, computing the previous prime by a downward search with a trial-division
primality test proved equal to `Nat.Prime`. The previous prime is identified with
`Nat.nth Nat.Prime k` through `Nat.le_nth_of_lt_nth_succ`.
-/

namespace A182126H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def prevP : ℕ → ℕ
  | 0 => 0
  | n + 1 => if ptest n then n else prevP n

theorem prevP_eq (q : ℕ) (hq : ptest q = true) : ∀ r, q < r →
    (∀ x, q < x → x < r → ptest x = false) → prevP r = q := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ n ih =>
    intro hqr hx
    simp only [prevP]
    by_cases hn : ptest n = true
    · rw [if_pos hn]
      by_contra hne
      have := hx n (by omega) (by omega)
      rw [hn] at this
      exact absurd this (by decide)
    · rw [if_neg hn]
      have hqn : q ≠ n := by rintro rfl; exact hn hq
      exact ih (by omega) (fun x h1 h2 => hx x h1 (by omega))

def allok : Bool := (List.range 10001).all fun r =>
  !ptest r || decide (r < 311) || decide ((r - prevP (prevP r)) * (r - prevP r) < r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allok_true : allok = true := by decide +kernel

theorem count311 : Nat.count Nat.Prime 311 = 63 := by decide +kernel

end A182126H1

open A182126H1 in
theorem OMA.solution : OMA.R_OeisA182126_conjecture2_R2.H1 := by
  intro k hk hr
  have hinf := Nat.infinite_setOfPred_prime
  have hmono := Nat.nth_strictMono hinf
  have hpr : ∀ n, (Nat.nth Nat.Prime n).Prime := fun n => Nat.nth_mem_of_infinite hinf n
  have h311 : 311 ≤ Nat.nth Nat.Prime (k + 2) := by
    have h1 : Nat.nth Nat.Prime 63 = 311 := by
      rw [← count311]; exact Nat.nth_count (by norm_num)
    rw [← h1]
    exact hmono.monotone (by omega)
  have hgap : ∀ n x, Nat.nth Nat.Prime n < x → x < Nat.nth Nat.Prime (n + 1) →
      ptest x = false := by
    intro n x h1 h2
    by_contra hc
    have hxp : x.Prime := (ptest_iff x).mp (by simpa using hc)
    have := Nat.le_nth_of_lt_nth_succ h2 hxp
    omega
  have hq : prevP (Nat.nth Nat.Prime (k + 2)) = Nat.nth Nat.Prime (k + 1) :=
    prevP_eq _ ((ptest_iff _).mpr (hpr _)) _ (hmono (by omega)) (fun x h1 h2 => hgap (k + 1) x h1 h2)
  have hp : prevP (Nat.nth Nat.Prime (k + 1)) = Nat.nth Nat.Prime k :=
    prevP_eq _ ((ptest_iff _).mpr (hpr _)) _ (hmono (by omega)) (fun x h1 h2 => hgap k x h1 h2)
  have h := allok_true
  simp only [allok, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rcases h (Nat.nth Nat.Prime (k + 2)) (by omega) with (h2 | h2) | h2
  · rw [(ptest_iff _).mpr (hpr _)] at h2
    exact absurd h2 (by decide)
  · omega
  · rw [hq, hp] at h2
    exact h2
