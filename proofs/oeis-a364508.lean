import OMAStatements.S_oeis_a364508
import Mathlib

/-!
# Proof of OEIS A364508: `a(n * p^r) ≡ a(n * p^(r-1)) [MOD p^(3*r)]`

For `a(n) = (7n)! (6n)! (2n)! / ((4n)!² (3n)!² n!)`, prime `p ≥ 5`, `n ≥ 1`, `r ≥ 1`:
- factor out multiples of `p` via `(k * p)! = U(k * p) * p^k * k!`;
- prove `U(m * p^r) ≡ U(p^r)^m [MOD p^(3*r)]` by pairing `u` with `-u` in `(ZMod (p^r))ˣ`,
  expanding to first order mod `(p^r)^3`, and vanishing `∑ u⁻² = 0` in `ZMod (p^r)`;
- prove integrality of `a(k)` via Legendre's formula and the mod-12 floor inequality;
- cancel `(p^M)^15` and the unit `U(p^r)^(15*n)` mod `p^(3*r)`.
-/

open Finset ZMod
open scoped Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a364508.main := by
  intro p n r hp h5 _ hr
  set Q := p ^ r
  let R := ZMod (Q ^ 3)
  let Z := ZMod Q
  let U k := ∏ j ∈ range k, if p ∣ j then 1 else j
  have Ua a b : U (a + b) = U a * _ := prod_range_add (fun j => if p ∣ j then 1 else j) a b
  have : 5 ≤ Q := h5.trans (Nat.le_self_pow hr.ne' p)
  have : NeZero Q := ⟨by omega⟩
  have : Nontrivial Z := nontrivial_iff.2 (by omega)
  have F k : (k * p)! = U (k * p) * p ^ k * k ! := Nat.rec (by simp [U]) (fun k ih => by
    rw [Nat.succ_mul, ← prod_range_add_one_eq_factorial, prod_range_add,
      prod_range_add_one_eq_factorial, ih, Ua, pow_succ, Nat.factorial_succ,
      congrArg range (by omega : p = p - 1 + 1), prod_range_succ, prod_range_succ']
    simp [dvd_mul_left, add_assoc, Nat.sub_add_cancel hp.pos]
    rw [prod_congr rfl fun j hj => if_neg fun h => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p k)).1 h)
      simp at hj; omega]
    ring) k
  let g : R →+* Z := castHom (dvd_pow_self Q (by simp)) Z
  have iR (x : R) (h : IsUnit (g x)) : IsUnit x := by
    rw [← natCast_zmod_val x] at h ⊢; rw [map_natCast, isUnit_iff_coprime] at h
    rw [isUnit_iff_coprime]; exact h.pow_right 3
  have iZ (x : Z) : IsUnit x ↔ ¬ p ∣ x.val := by
    conv_lhs => rw [← natCast_zmod_val x]
    rw [isUnit_iff_coprime, Nat.coprime_pow_right_iff hr, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hu (k : ℕ) (hk : 0 < k ∧ k < 5) : IsUnit (k : Z) :=
    (iZ k).2 fun h => by rw [val_natCast_of_lt (by omega)] at h; have := Nat.le_of_dvd hk.1 h; omega
  let f (u : Zˣ) : R := u.1.val
  have gf (u : Zˣ) : g (f u) = u := by rw [map_natCast, natCast_zmod_val]
  have fu u := iR _ (gf u ▸ u.isUnit)
  have hn (u : Zˣ) : f (-u) = Q - f u := by
    dsimp [f]; rw [neg_val, if_neg u.ne_zero, Nat.cast_sub u.1.val_lt.le]
  set V : R := ∏ u : Zˣ, f u
  have hV : IsUnit V := IsUnit.prod_iff.2 fun u _ => fu u
  have rv (h : Zˣ → R) : ∏ u, h (-u) = ∏ u, h u :=
    Fintype.prod_equiv (Equiv.neg _) _ _ fun _ => rfl
  have q3 : (Q : R) ^ 3 = 0 := by rw [← Nat.cast_pow, natCast_self]
  let a (u : Zˣ) : R := f u * f (-u)
  have au u := mul_inv_of_unit (a u) ((fu u).mul (fu (-u)))
  set S : R := ∑ u : Zˣ, (a u)⁻¹
  have hS : (Q : R) ^ 2 * S = 0 := by
    obtain ⟨k, hk⟩ := (natCast_eq_zero_iff S.val Q).1 (by
      rw [← map_natCast g, natCast_zmod_val, map_sum]
      have ht (u : Zˣ) : g (a u)⁻¹ = -u.2 ^ 2 := by
        have h2 := congr_arg g (au u); simp [a, gf] at h2
        linear_combination -u.2 ^ 2 * h2 - g (a u)⁻¹ * (u.2 * u + 1) * u.4
      simp_rw [ht, sum_neg_distrib, neg_eq_zero]
      let v := (hu 2 (by simp)).unit
      have e := Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ (fun u : Zˣ => (↑u⁻¹ : Z) ^ 2) fun _ => rfl
      simp [mul_inv_rev, mul_pow, ← sum_mul, v] at e
      exact (hu 3 (by simp)).mul_left_cancel (by linear_combination e))
    rw [← natCast_zmod_val S, hk]; push_cast; linear_combination k * q3
  have hU m : (U (m * Q) : R) = V ^ m := Nat.rec (by simp [U]) (fun m ih => by
    rw [Nat.succ_mul, pow_succ _ m, Ua, Nat.cast_mul, ih]
    congr 1
    simp [R, Nat.dvd_add_right (show p ∣ m * Q from (dvd_pow_self p hr.ne').mul_left m), prod_ite]
    refine (prod_bij (fun (u : Zˣ) _ => u.1.val)
      (fun u _ => by simp [u.1.val_lt, (iZ u).1 u.isUnit])
      (fun _ _ _ _ h => Units.ext <| val_injective _ h)
      (fun j h => let ⟨h1, h2⟩ := mem_filter.1 h; let hv := val_natCast_of_lt (mem_range.1 h1)
        ⟨((iZ j).2 (by rwa [hv])).unit, mem_univ _, hv⟩) fun _ _ => rfl).symm.trans ?_
    set B : R := ∏ u : Zˣ, (m * Q + f u)
    set c : R := m * (m + 1)
    set d : R := c * Q ^ 2
    have hl : ∀ s, ∏ u ∈ s, (1 + d * (a u)⁻¹) = 1 + d * ∑ u ∈ s, (a u)⁻¹ :=
      Finset.induction (by simp) fun x s hx ih => by
        rw [prod_insert hx, ih, sum_insert hx]
        linear_combination (a x)⁻¹ * (∑ u ∈ s, (a u)⁻¹) * c ^ 2 * Q * q3
    have b2 : B ^ 2 = V ^ 2 := by
      rw [sq]; conv_lhs => arg 2; simp only [B]; rw [← rv]
      rw [← prod_mul_distrib]
      trans ∏ u : Zˣ, a u * (1 + d * (a u)⁻¹)
      · exact prod_congr rfl fun u _ => by linear_combination m * Q * hn u - d * au u - (rfl : a u = f u * f (-u))
      · rw [prod_mul_distrib, hl, show ∏ u : Zˣ, a u = V ^ 2 by simp [a, prod_mul_distrib, rv, sq, V]]
        linear_combination V ^ 2 * c * hS
    exact (iR (B + V) (by
      rw [map_add, show g B = g V by simp [B, V, (map_natCast g Q).trans (natCast_self Q)],
        ← two_mul]; exact (hu 2 (by simp)).mul (hV.map g))).mul_left_cancel (by linear_combination b2)) m
  have D k : (4 * k)! ^ 2 * (3 * k)! ^ 2 * k ! ∣ (7 * k)! * (6 * k)! * (2 * k)! := by
    rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
    intro q; by_cases hq : q.Prime
    · have : Fact q.Prime := ⟨hq⟩
      have pf c (hc : c ≤ 7) := padicValNat_factorial (p := q) (n := c * k) (b := 7 * k + 1) <|
        Nat.log_lt_of_lt_pow' (by omega) (by have := Nat.lt_pow_self (n := 7 * k + 1) hq.one_lt; nlinarith)
      have p1 := pf 1 (by simp); simp at p1
      simp [Nat.factorization_def _ hq, Nat.factorial_ne_zero, pf, p1, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [show 7 * k = 4 * k + 3 * k by omega]
      have h7 := @Nat.div_add_div_le_add_div (4 * k) (3 * k) (q ^ i)
      have d a b (h : a * (b + 1) = 12) : a * k / q ^ i = (12 * k / q ^ i) / (b + 1) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right _ _ b.succ_pos, mul_right_comm, h]
      have h1 := d 1 11 rfl; simp at h1
      rw [d 4 2 rfl, d 3 3 rfl] at h7 ⊢; rw [h1, d 6 1 rfl, d 2 5 rfl]; omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  set N := n * Q
  set M := n * p ^ (r - 1)
  have hN : N = M * p := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have hf c : (c * N)! = U (c * N) * (p ^ M) ^ c * (c * M)! := by
    have := F (c * M); rwa [mul_assoc, ← hN, mul_comm c M, pow_mul, mul_comm M c] at this
  set X := U (7 * N) * U (6 * N) * U (2 * N)
  set Y := U (4 * N) ^ 2 * U (3 * N) ^ 2 * U N
  let A := OMA.S_oeis_a364508.a
  have hE : A N * Y = A M * X := by
    refine Nat.mul_right_cancel (by positivity : 0 < (p ^ M) ^ 15 * ((4 * M)! ^ 2 * (3 * M)! ^ 2 * M !)) ?_
    have h1 : A N * _ = _ := Nat.div_mul_cancel (D N)
    have h2 : A M * _ = _ := Nat.div_mul_cancel (D M)
    have f1 := hf 1; simp at f1
    simp only [hf, f1] at h1
    linear_combination h1 - X * (p ^ M) ^ 15 * h2
  rw [mul_comm 3 r, pow_mul, ← natCast_eq_natCast_iff]
  have hc c : (U (c * N) : R) = (V ^ n) ^ c := by
    have := hU (c * n); rwa [mul_assoc, mul_comm c n, pow_mul] at this
  have c1 := hc 1; simp at c1
  have hz := congr_arg (Nat.cast (R := R)) hE
  simp [R, X, Y, hc, c1] at hz
  exact ((hV.pow n).pow 15).mul_right_cancel (by linear_combination hz)
