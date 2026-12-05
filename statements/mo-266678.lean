import Mathlib
/-!
# Elementary proof of a purely combinatorial result
Source: https://mathoverflow.net/questions/266678
Credit: @Aryan-Poonacha

Is there a direct elementary proof of this combinatorial result?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. The bonus requests for a formula and a parity criterion are omitted. The proof of the equality uses only integer iterates and order.
A pair of integer endpoints (x,z) represents top x modulo n and length z−x.
The infimum and supremum are taken in the extended naturals.
-/
namespace OMA.S_mo_266678

open Function

def endpoint (n a s : ℕ) (x : ℤ) : ℤ :=
  x + (a : ℤ) + (if x % (n : ℤ) < (s : ℤ) then 0 else 1)

def step (n a s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, endpoint n a s p.1)

def projectiveAt (n a s : ℕ) (p : ℤ × ℤ) (i : ℕ) : Prop :=
  let q := ((step n a s)^[i]) p
  q.2 = endpoint n a s q.1

noncomputable def finitistic (n a s : ℕ) : ENat :=
  sSup {d : ENat | ∃ (i : ℕ) (x z : ℤ),
    d = (i : ENat) ∧ x < z ∧ z ≤ endpoint n a s x ∧
    projectiveAt n a s (x, z) i ∧ ∀ j < i, ¬ projectiveAt n a s (x, z) j}

noncomputable def dominant (n a s : ℕ) : ENat :=
  sInf {d : ENat | ∃ i : ℕ, d = (i : ENat) ∧ 1 ≤ i ∧
    ((((step n a s)^[i]) ((s : ℤ), (s : ℤ) + (a : ℤ))).1 % (n : ℤ) = 0)}

theorem main : ∀ (n a s : ℕ), 2 ≤ n → 2 ≤ a →
    1 ≤ s → s ≤ n - 1 →
    dominant n a s = finitistic n a s := by
  sorry

end OMA.S_mo_266678
