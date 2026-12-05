import OMAReductions.R_oeis_a232186_R1
import Mathlib.Tactic

-- Step oeis-a232186.R1.H1: hypothesis H1 of reduction oeis-a232186.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (p, q) packed 13 bits per n into one natural number, each checked by `decide`.

namespace PolyH1_oeis_a232186

/-- The target property. -/
def P (n : ℕ) : Prop := ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

/-- `noDiv p f d = true` means no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (fuel `f`). -/
def noDiv (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt p (d * d) || (!(Nat.beq (p % d) 0) && noDiv p f (d + 1))

theorem noDiv_sound (p : Nat) : ∀ f d, noDiv p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdvd
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with h | h
      · subst h
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at h1
      · exact ih (d + 1) h2 m h hmm hdvd

/-- Trial-division primality test. -/
def isPrimeB (p : Nat) : Bool := Nat.ble 2 p && noDiv p p 2

theorem isPrimeB_sound (p : Nat) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hne : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hne
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound p p 2 hnd p.minFac hmp.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd p)


/-- The check for one `n`, with the witnesses unpacked from `f`. -/
def ok (n f : ℕ) : Bool := decide (0 < (f / 64 % 128)) && decide (n = (f / 1 % 64) + (f / 64 % 128)) && isPrimeB ((f / 1 % 64)) && isPrimeB ((f / 1 % 64) ^ 3 + n * (f / 64 % 128) ^ 2)

theorem ok_sound {n f : ℕ} (h : ok n f = true) : P n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  exact ⟨(f / 1 % 64), (f / 64 % 128), h0, h1, isPrimeB_sound _ h2, isPrimeB_sound _ h3⟩

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, w => ok n (w % 8192) && go k (n + 1) (w / 8192)

theorem go_sound : ∀ k n w, go k n w = true → ∀ m, n ≤ m → m < n + k → P m
  | 0, _, _, _, m, h1, h2 => by omega
  | k + 1, n, w, h, m, h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    by_cases hmn : m = n
    · subst hmn; exact ok_sound h.1
    · exact go_sound k (n + 1) (w / 8192) h.2 m (by omega) (by omega)

def W : ℕ := 101550954238198818876247755745739897769592297474060676749170362349346140388612226291200630008742069408118047808948653272265750293637996319112396266678556375484545051708550740830240796773719956679730870151346693588309519760482970403288576268080071214710165169456972550362718428191786810944851901669862266360873478041825902201898718622102383253529928745283470350207870157940130945982530

theorem cert : go 98 3 W = true := by decide +kernel

theorem solution' : OMA.R_oeis_a232186_R1.H1 := by
  intro n h1 h2
  exact go_sound 98 3 W cert n (by omega) (by omega)

end PolyH1_oeis_a232186

theorem OMA.solution : OMA.R_oeis_a232186_R1.H1 := PolyH1_oeis_a232186.solution'
