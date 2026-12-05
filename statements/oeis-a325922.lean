import Mathlib

/-!
# Motzkin excursions classified by humps and peaks

Source: https://oeis.org/A325922. Related entries: A325924 and A307557.

All three sequences start at index zero. The excursion counter builds
nonnegative walks using up, level and down steps and requires a return to
height zero. A down step completes a peak UD when the preceding step was
up. It completes a hump U H* D when the last nonlevel step was up. In
particular a peak is also a hump. The terminal counts select even peak
parity and the requested hump parity, zero for A325922 and one for A325924.

A307557 counts nonnegative meanders whose level steps occur only at even
height. A meander may end at any height, so every completed branch
contributes one. Both counters start at height zero.
-/

namespace OMA.S_oeis_a325922

def exc (wanted : ℕ) : ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ
  | 0,h,_,_,peaks,humps => if h=0 ∧ peaks%2=0 ∧ humps%2=wanted then 1 else 0
  | n+1,h,prevUp,lastRise,peaks,humps =>
      exc wanted n (h+1) true true peaks humps +
      exc wanted n h false lastRise peaks humps +
      match h with
      | 0 => 0
      | j+1 => exc wanted n j false false
          (if prevUp then peaks+1 else peaks) (if lastRise then humps+1 else humps)

def a (n : ℕ) : ℕ := exc 0 n 0 false false 0 0
def oddHumps (n : ℕ) : ℕ := exc 1 n 0 false false 0 0

def meander : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,h => meander n (h+1) + (if h%2=0 then meander n h else 0) +
      match h with
      | 0 => 0
      | j+1 => meander n j

theorem main : ∀ n : ℕ, a n + oddHumps n = meander n 0 := by
  sorry

end OMA.S_oeis_a325922
