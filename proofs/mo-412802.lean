import OMAStatements.S_mo_412802
import Mathlib

/-!
# The coprime regime of the gcd recurrence

Write `A` for the affine map `(x, y) ↦ (y, x + y + c)`.

* As long as all earlier pairs of the orbit are coprime, the orbit is the orbit of `A` on `(1, 1)`
  (`orbit_cast`, read modulo any `p`).
* `J (x, y) = ((y + c)^2 - (x + c) (y + c) - (x + c)^2)^2` is invariant under `A` (Cassini).
  If `A^n (1, 1) = (0, 0)` modulo `p` then `c^4 = (c + 1)^4` modulo `p`, that is `p` divides
  `(2 c + 1) (2 c (c + 1) + 1)`.
* `A` is injective, so on the `p^2` pairs modulo `p` the orbit of `(1, 1)` is periodic with a
  period at most `p^2`: a zero at some time gives a zero at a time below `p^2`.
* Hence the orbit is coprime at all times as soon as no prime divisor of the obstruction sees
  `(0, 0)`; for `c = 9` the obstruction is `19 * 181`, with periods `18` and `90`.
* For `c = 4` the step map is homogeneous, and `orbit 4 15 = 45 * orbit 4 9`.
-/

namespace OMA.B412802

open OMA.S_mo_412802

theorem orbit_succ (c n : ℕ) : orbit c (n + 1) =
    ((orbit c n).2, (orbit c n).1 + (orbit c n).2 + c * Nat.gcd (orbit c n).1 (orbit c n).2) :=
  rfl

theorem orbit_cast (c p : ℕ) : ∀ n : ℕ,
    (∀ m < n, Nat.Coprime (orbit c m).1 (orbit c m).2) →
    (affine (c : ZMod p))^[n] (1, 1) =
      (((orbit c n).1 : ZMod p), ((orbit c n).2 : ZMod p)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [orbit]
  | succ n ih =>
    intro h
    have hc : Nat.gcd (orbit c n).1 (orbit c n).2 = 1 := h n (Nat.lt_succ_self n)
    rw [Function.iterate_succ_apply', ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), orbit_succ, hc]
    refine Prod.ext rfl ?_
    show ((orbit c n).1 : ZMod p) + ((orbit c n).2 : ZMod p) + (c : ZMod p) =
      (((orbit c n).1 + (orbit c n).2 + c * 1 : ℕ) : ZMod p)
    push_cast
    ring

/-- The square of the Cassini quantity of the shifted pair. -/
def J {R : Type} [CommRing R] (c : R) (z : R × R) : R :=
  ((z.2 + c) ^ 2 - (z.1 + c) * (z.2 + c) - (z.1 + c) ^ 2) ^ 2

theorem J_affine {R : Type} [CommRing R] (c : R) (z : R × R) : J c (affine c z) = J c z := by
  simp only [J, affine]
  ring

theorem J_iter {R : Type} [CommRing R] (c : R) (z : R × R) (n : ℕ) :
    J c ((affine c)^[n] z) = J c z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', J_affine, ih]

theorem dvd_obs (c p n : ℕ) (h : (affine (c : ZMod p))^[n] (1, 1) = (0, 0)) :
    p ∣ obstruction c := by
  have h1 := J_iter (c : ZMod p) (1, 1) n
  rw [h] at h1
  simp only [J] at h1
  rw [← ZMod.natCast_eq_zero_iff]
  unfold obstruction
  push_cast
  linear_combination (-1 : ZMod p) * h1

theorem affine_inj {R : Type} [CommRing R] (c : R) : Function.Injective (affine c) := by
  intro z w h
  simp only [affine, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext ?_ h1
  rw [h1] at h2
  exact add_right_cancel (add_right_cancel h2)

/-- An injective self-map of a finite type: every iterate is reached before time `card`. -/
theorem iter_small {α : Type} [Fintype α] (f : α → α) (hf : Function.Injective f) (z : α)
    (n : ℕ) : ∃ j, j < Fintype.card α ∧ f^[j] z = f^[n] z := by
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => f^[i.val] z) (by simp)
  have key : ∀ i j : ℕ, i < j → j ≤ Fintype.card α → f^[i] z = f^[j] z →
      ∃ j, j < Fintype.card α ∧ f^[j] z = f^[n] z := by
    intro i j hij hj he
    have hd : f^[j - i] z = z := by
      apply hf.iterate i
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact he.symm
    have hper : Function.IsPeriodicPt f (j - i) z := hd
    refine ⟨n % (j - i), ?_, hper.iterate_mod_apply n⟩
    have : n % (j - i) < j - i := Nat.mod_lt _ (by omega)
    omega
  have hx := x.isLt
  have hy := y.isLt
  rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
  · exact key x.val y.val h (by omega) he
  · exact key y.val x.val h (by omega) he.symm

/-- If no prime divisor of the obstruction ever sees `(0, 0)`, the orbit stays coprime. -/
theorem coprime_of_avoid (c : ℕ)
    (H : ∀ p : ℕ, p.Prime → p ∣ obstruction c →
      ∀ n, (affine (c : ZMod p))^[n] (1, 1) ≠ (0, 0)) :
    ∀ n, Nat.Coprime (orbit c n).1 (orbit c n).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hn
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have h3 := orbit_cast c p n ih
    have e1 : ((orbit c n).1 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    have e2 : ((orbit c n).2 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    rw [e1, e2] at h3
    exact H p hp (dvd_obs c p n h3) n h3

theorem part1 (c : ℕ) : (∀ n, (orbit c n).1.Coprime (orbit c n).2) ↔
    ∀ p, p.Prime → p ∣ obstruction c → avoidsZero c p := by
  constructor
  · intro h p hp _
    unfold avoidsZero
    intro j _ hz
    have h3 := orbit_cast c p j (fun m _ => h m)
    rw [hz] at h3
    have e := Prod.mk.inj h3
    have d1 : p ∣ (orbit c j).1 := (ZMod.natCast_eq_zero_iff _ _).mp e.1.symm
    have d2 : p ∣ (orbit c j).2 := (ZMod.natCast_eq_zero_iff _ _).mp e.2.symm
    have d := Nat.dvd_gcd d1 d2
    have hg : Nat.gcd (orbit c j).1 (orbit c j).2 = 1 := h j
    rw [hg] at d
    exact hp.one_lt.ne' (Nat.dvd_one.mp d)
  · intro H
    apply coprime_of_avoid
    intro p hp hd n hz
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨j, hj, hjz⟩ := iter_small (affine (c : ZMod p)) (affine_inj _) (1, 1) n
    have hcard : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    rw [hcard] at hj
    exact H p hp hd j hj (hjz.trans hz)

theorem avoid9 : ∀ p : ℕ, p.Prime → p ∣ obstruction 9 →
    ∀ n, (affine ((9 : ℕ) : ZMod p))^[n] (1, 1) ≠ (0, 0) := by
  intro p hp hd
  have hob : obstruction 9 = 19 * 181 := by decide
  rw [hob] at hd
  have h181 : Nat.Prime 181 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · have hp19 : p = 19 := (Nat.prime_dvd_prime_iff_eq hp h19).mp h
    subst hp19
    intro n
    have hper : (affine ((9 : ℕ) : ZMod 19))^[18] (1, 1) = (1, 1) := by decide +kernel
    have hper' : Function.IsPeriodicPt (affine ((9 : ℕ) : ZMod 19)) 18 (1, 1) := hper
    rw [← hper'.iterate_mod_apply n]
    have hall : ∀ j, j < 18 → (affine ((9 : ℕ) : ZMod 19))^[j] (1, 1) ≠ (0, 0) := by
      decide +kernel
    exact hall _ (Nat.mod_lt _ (by norm_num))
  · have hp181 : p = 181 := (Nat.prime_dvd_prime_iff_eq hp h181).mp h
    subst hp181
    intro n
    have hper : (affine ((9 : ℕ) : ZMod 181))^[90] (1, 1) = (1, 1) := by decide +kernel
    have hper' : Function.IsPeriodicPt (affine ((9 : ℕ) : ZMod 181)) 90 (1, 1) := hper
    rw [← hper'.iterate_mod_apply n]
    have hall : ∀ j, j < 90 → (affine ((9 : ℕ) : ZMod 181))^[j] (1, 1) ≠ (0, 0) := by
      decide +kernel
    exact hall _ (Nat.mod_lt _ (by norm_num))

theorem part2 : ∀ n, (orbit 9 n).1 + 9 = 10 * Nat.fib (n + 1) ∧
    (orbit 9 n).1.Coprime (orbit 9 n).2 := by
  have hc := coprime_of_avoid 9 avoid9
  have hpair : ∀ n, (orbit 9 n).1 + 9 = 10 * Nat.fib (n + 1) ∧
      (orbit 9 n).2 + 9 = 10 * Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by decide, by decide⟩
    | succ n ih =>
      have hg : Nat.gcd (orbit 9 n).1 (orbit 9 n).2 = 1 := hc n
      rw [orbit_succ, hg]
      refine ⟨ih.2, ?_⟩
      show (orbit 9 n).1 + (orbit 9 n).2 + 9 * 1 + 9 = 10 * Nat.fib (n + 1 + 2)
      rw [Nat.fib_add_two (n := n + 1)]
      have i1 := ih.1
      have i2 := ih.2
      have i3 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
      omega
  exact fun n => ⟨(hpair n).1, hc n⟩

theorem scale4 : ∀ n, orbit 4 (n + 15) =
    (45 * (orbit 4 (n + 9)).1, 45 * (orbit 4 (n + 9)).2) := by
  intro n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have e1 : n + 1 + 15 = (n + 15) + 1 := by ring
    have e2 : n + 1 + 9 = (n + 9) + 1 := by ring
    rw [e1, e2, orbit_succ 4 (n + 15), orbit_succ 4 (n + 9), ih]
    refine Prod.ext rfl ?_
    show 45 * (orbit 4 (n + 9)).1 + 45 * (orbit 4 (n + 9)).2 +
        4 * Nat.gcd (45 * (orbit 4 (n + 9)).1) (45 * (orbit 4 (n + 9)).2) =
      45 * ((orbit 4 (n + 9)).1 + (orbit 4 (n + 9)).2 +
        4 * Nat.gcd (orbit 4 (n + 9)).1 (orbit 4 (n + 9)).2)
    rw [Nat.gcd_mul_left]
    ring

end OMA.B412802

open OMA.S_mo_412802 OMA.B412802 in
theorem OMA.solution : type_of% @OMA.S_mo_412802.main :=
  ⟨part1, part2, fun n => by rw [scale4 n]⟩
