import FormalConjectures.OEIS.«231830»
import Mathlib

/-!
The modular orbit of a(n+1) minus one uses T(x) = x(x+1)^2.
The first-hit and prime-residue arguments are from the merged R1 file.

Away from a critical encounter, the second base-p digit follows an affine
recurrence along the first digit. At a critical encounter, the identity
27 T(x) + 4 = (3x+1)^2(3x+4) resets the entire state modulo p^2 to a
residue determined by p alone. The two hypotheses address those different
orbits.
-/

namespace OMA.R_OeisA231830_conjecture_R2

open OeisA231830 (a)

private theorem a_pos (n : ℕ) : 0 < a n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      change 0 < (a (n + 1) - 1) * a (n + 1) ^ 2 + 1
      omega

private theorem predecessor_step (n : ℕ) :
    a (n + 2) - 1 = (a (n + 1) - 1) * ((a (n + 1) - 1) + 1) ^ 2 := by
  change ((a (n + 1) - 1) * a (n + 1) ^ 2 + 1) - 1 = _
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel (a_pos (n + 1))]

private theorem orbit_modEq (m n : ℕ) :
    let orbit := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m)
    Nat.ModEq m (orbit n) (a (n + 1) - 1) := by
  dsimp only
  induction n with
  | zero =>
    change Nat.ModEq m (4 % m) 4
    exact Nat.mod_modEq _ _
  | succ n ih =>
    rw [predecessor_step]
    change Nat.ModEq m ((_ * (_ + 1) ^ 2) % m) _
    exact (Nat.mod_modEq _ _).trans (ih.mul ((ih.add_right 1).pow 2))

private theorem dvd_iff_orbit (m n : ℕ) :
    let orbit := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m)
    m ∣ a (n + 1) ↔ (orbit n + 1) % m = 0 := by
  dsimp only
  have he := (orbit_modEq m n).add_right 1
  rw [Nat.sub_add_cancel (a_pos (n + 1))] at he
  unfold Nat.ModEq at he
  rw [Nat.dvd_iff_mod_eq_zero, he]

private theorem coprime_of_lt {i j : ℕ} (hij : i < j) : (a i).Coprime (a j) := by
  have h : Nat.ModEq (a i) (a j) 1 := by
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => have : i = 0 := by omega
                subst i
                exact Nat.modEq_one
      | succ j =>
        by_cases h : i = j + 1
        · subst i
          change Nat.ModEq (a (j + 1)) ((a (j + 1) - 1) * a (j + 1) ^ 2 + 1) 1
          have hzero : Nat.ModEq (a (j + 1)) (a (j + 1)) 0 := by simp [Nat.ModEq]
          simpa using ((Nat.ModEq.refl (a (j + 1) - 1)).mul (hzero.pow 2)).add_right 1
        · have hprev := ih (by omega)
          have hsub : Nat.ModEq (a i) (a (j + 1) - 1) 0 := by
            apply Nat.ModEq.add_right_cancel' 1
            rw [Nat.sub_add_cancel (a_pos (j + 1)), zero_add]
            exact hprev
          change Nat.ModEq (a i) ((a (j + 1) - 1) * a (j + 1) ^ 2 + 1) 1
          simpa using (hsub.mul (Nat.ModEq.refl (a (j + 1) ^ 2))).add_right 1
  exact (Nat.coprime_of_mul_modEq_one 1 (by simpa using h)).symm

private theorem term_eq_square_add_one (n : ℕ) : ∃ x : ℕ, a n = (2 * x) ^ 2 + 1 := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      refine ⟨x * a (n + 1), ?_⟩
      change (a (n + 1) - 1) * a (n + 1) ^ 2 + 1 = _
      have hsub : a (n + 1) - 1 = (2 * x) ^ 2 := by rw [hx]; omega
      rw [hsub]
      ring

private theorem prime_divisor_mod_four {n p : ℕ} (hp : p.Prime) (hd : p ∣ a n) : p % 4 = 1 := by
  obtain ⟨x, hx⟩ := term_eq_square_add_one n
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [hx, mul_pow] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (a n) p).mpr hd
  rw [hx] at hz
  push_cast at hz
  have hsq : (2 * (x : ZMod p)) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem orbit_add_eq (step : ℕ → ℕ) (seed i j d : ℕ) :
    let orbit := Nat.rec (motive := fun _ => ℕ) seed (fun _ x => step x)
    orbit i = orbit j → orbit (i + d) = orbit (j + d) := by
  dsimp only
  intro h
  induction d with
  | zero => simpa using h
  | succ d ih => exact congrArg step ih

private theorem index_le_prime_of_dvd {p n : ℕ} (hp : p.Prime) (hd : p ∣ a n) : n ≤ p := by
  cases n with
  | zero => omega
  | succ n =>
    let step := fun x : ℕ => (x * (x + 1) ^ 2) % p
    let orbit := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => step x)
    have orbit_lt (j : ℕ) : orbit j < p := by
      cases j <;> exact Nat.mod_lt _ hp.pos
    let f (i : Fin (n + 1)) : Fin p := ⟨orbit i.val, orbit_lt i.val⟩
    have distinct {i j : Fin (n + 1)} (hlt : i.val < j.val) (heq : f i = f j) : False := by
      have he := orbit_add_eq step (4 % p) i.val j.val (n - j.val) (congrArg Fin.val heq)
      change orbit (i.val + (n - j.val)) = orbit (j.val + (n - j.val)) at he
      have hj : j.val + (n - j.val) = n := by omega
      rw [hj] at he
      have hi : p ∣ a (i.val + (n - j.val) + 1) := by
        apply (dvd_iff_orbit p _).mpr
        change (orbit (i.val + (n - j.val)) + 1) % p = 0
        rw [he]
        exact (dvd_iff_orbit p n).mp hd
      have hcop := coprime_of_lt (i := i.val + (n - j.val) + 1) (j := n + 1) (by omega)
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hi hd) hcop
    have hinj : Function.Injective f := by
      intro i j he
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (distinct h he).elim
      · exact h
      · exact (distinct h he.symm).elim
    simpa using Fintype.card_le_of_injective f hinj

private theorem linearized_step (p r c : ℕ) :
    Nat.ModEq (p^2) ((r+p*c)*(r+p*c+1)^2)
      ((r*(r+1)^2)%p + p*((r*(r+1)^2)/p + (r+1)*(3*r+1)*c)) := by
  let t := r*(r+1)^2
  have split : t%p + p*(t/p) = t := Nat.mod_add_div t p
  have expand : (r+p*c)*(r+p*c+1)^2 =
      t + p*((r+1)*(3*r+1)*c) + p^2*(c^2*(3*r+2+p*c)) := by
    dsimp [t]
    ring
  have h0 : p^2*(c^2*(3*r+2+p*c)) ≡ 0 [MOD p^2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [expand]
  convert (Nat.ModEq.refl (t+p*((r+1)*(3*r+1)*c))).add h0 using 1
  · simp only [add_zero]
    change t%p + p*(t/p + (r+1)*(3*r+1)*c) = _
    rw [Nat.mul_add, ← add_assoc, split]

private theorem digit_lift {p : ℕ} {r c : ℕ → ℕ} (hr0 : r 0 = 4) (hc0 : c 0 = 0)
    (hr : ∀ i, r (i+1) = (r i*(r i+1)^2)%p)
    (hc : ∀ i, c (i+1) = (r i*(r i+1)^2)/p + (r i+1)*(3*r i+1)*c i) (n : ℕ) :
    Nat.ModEq (p^2) (r n + p*c n) (a (n+1)-1) := by
  induction n with
  | zero =>
    rw [hr0, hc0, OeisA231830.a_1]
    exact Nat.ModEq.refl _
  | succ n ih =>
    rw [hr n, hc n, predecessor_step]
    exact (linearized_step p (r n) (c n)).symm.trans (ih.mul ((ih.add_right 1).pow 2))

private theorem critical_reset {p i : ℕ} (h : p ∣ 3*(a (i+1)-1)+1) :
    p^2 ∣ 27*(a (i+2)-1)+4 := by
  rw [predecessor_step]
  have identity :
      27*((a (i+1)-1)*((a (i+1)-1)+1)^2)+4 =
        (3*(a (i+1)-1)+1)^2*(3*(a (i+1)-1)+4) := by ring
  rw [identity]
  exact (pow_dvd_pow_of_dvd h 2).trans (dvd_mul_right _ _)

private theorem iterate_from (i j : ℕ) :
    Nat.rec (motive := fun _ => ℕ) (a (i+2)-1) (fun _ y => y*(y+1)^2) j =
      a (i+1+j+1)-1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    conv_rhs => rw [show i+1+(j+1)+1 = (i+1+j)+2 by omega, predecessor_step]
    change
      (Nat.rec (motive := fun _ => ℕ) (a (i+2)-1) (fun _ y => y*(y+1)^2) j) *
        ((Nat.rec (motive := fun _ => ℕ) (a (i+2)-1) (fun _ y => y*(y+1)^2) j)+1)^2 = _
    rw [ih]

/-- The affine carry at a first hit, when the orbit avoids the critical residue. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n < p,
    let r := Nat.rec (motive := fun _ => ℕ) (4%p) (fun _ x => (x*(x+1)^2)%p)
    let c := Nat.rec (motive := fun _ => ℕ) 0
      (fun i t => (r i*(r i+1)^2)/p + (r i+1)*(3*r i+1)*t)
    r n = p-1 → (∀ i < n, (3*r i+1)%p ≠ 0) → ¬ p ∣ c n+1

/-- After a critical encounter, check the orbit from the reset residue. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ i j : ℕ, i+1+j < p →
    let r := Nat.rec (motive := fun _ => ℕ) (4%p) (fun _ x => (x*(x+1)^2)%p)
    (3*r i+1)%p = 0 →
    ∀ seed : ℕ, (27*seed+4)%p^2 = 0 →
      (Nat.rec (motive := fun _ => ℕ) seed (fun _ x => x*(x+1)^2) j + 1)%p^2 ≠ 0

theorem main : H1 → H2 → type_of% @OeisA231830.conjecture := by
  intro regular critical n
  cases n with
  | zero => exact squarefree_one
  | succ n =>
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have hd2 : p^2 ∣ a (n+1) := by simpa only [pow_two] using hd
    have hdiv : p ∣ a (n+1) := (dvd_mul_right p p).trans hd
    have hp4 := prime_divisor_mod_four hp hdiv
    have hp5 : 4 < p := by have := hp.two_le; omega
    have hn : n < p := index_le_prime_of_dvd hp hdiv
    let r := Nat.rec (motive := fun _ => ℕ) (4%p) (fun _ x => (x*(x+1)^2)%p)
    let c := Nat.rec (motive := fun _ => ℕ) 0
      (fun i t => (r i*(r i+1)^2)/p + (r i+1)*(3*r i+1)*t)
    by_cases encounter : ∃ i < n, (3*r i+1)%p = 0
    · obtain ⟨i, hi, hit⟩ := encounter
      have hr : Nat.ModEq p (r i) (a (i+1)-1) := orbit_modEq p i
      have hm := ((Nat.ModEq.refl 3).mul hr).add_right 1
      have hzero : 3*r i+1 ≡ 0 [MOD p] := by simpa [Nat.ModEq] using hit
      have hdcrit : p ∣ 3*(a (i+1)-1)+1 :=
        Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hzero)
      let j := n-i-1
      have align : i+1+j = n := by dsimp [j]; omega
      apply critical p hp hp4 i j (by rw [align]; exact hn) hit (a (i+2)-1)
        (Nat.mod_eq_zero_of_dvd (critical_reset hdcrit))
      rw [iterate_from i j, align, Nat.sub_add_cancel (a_pos (n+1))]
      exact Nat.mod_eq_zero_of_dvd hd2
    · have havoid : ∀ i < n, (3*r i+1)%p ≠ 0 := by
        intro i hi hit
        exact encounter ⟨i, hi, hit⟩
      have hrlt : r n < p := by cases n <;> exact Nat.mod_lt _ hp.pos
      have hz : (r n+1)%p = 0 := (dvd_iff_orbit p n).mp hdiv
      have hterminal : r n = p-1 := by
        have hsmall : ¬ r n+1 < p := by
          intro h
          rw [Nat.mod_eq_of_lt h] at hz
          omega
        omega
      have hr0 : r 0 = 4 := Nat.mod_eq_of_lt hp5
      have digits : Nat.ModEq (p^2) (r n+p*c n) (a (n+1)-1) :=
        digit_lift hr0 (show c 0 = 0 from rfl) (fun _ => rfl) (fun _ => rfl) n
      have withOne := digits.add_right 1
      rw [Nat.sub_add_cancel (a_pos (n+1))] at withOne
      have modzero := withOne.trans (Nat.modEq_zero_iff_dvd.mpr hd2)
      have final : p^2 ∣ r n+p*c n+1 := Nat.modEq_zero_iff_dvd.mp modzero
      have heq : r n+p*c n+1 = p*(c n+1) := by
        rw [hterminal, Nat.mul_add, Nat.mul_one]
        omega
      rw [heq] at final
      rw [pow_two] at final
      have hcarry : p ∣ c n+1 := Nat.dvd_of_mul_dvd_mul_left hp.pos final
      exact regular p hp hp4 n hn hterminal havoid hcarry

end OMA.R_OeisA231830_conjecture_R2
