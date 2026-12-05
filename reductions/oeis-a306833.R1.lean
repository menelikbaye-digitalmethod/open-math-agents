import OMAStatements.S_oeis_a306833

namespace OMA.R_oeis_a306833_R1
open OMA.S_oeis_a306833

/-- An even-order starting point eventually visits an odd-order point. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → Odd m → Even (orderOf (2 : ZMod m)) →
  ∃ k : ℕ, Odd (orderOf (2 : ZMod (next^[k] m)))

/-- From a bad odd-order point, reach a good odd-order remainder or a smaller one. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → let d := orderOf (2 : ZMod m)
  Odd d → Even (m%d) → ∃ k : ℕ, let w := next^[k] m; let t := orderOf (2 : ZMod w)
    Odd t ∧ (Odd (w%t) ∨ w%t < m%d)

lemma congruence (m k : ℕ) : 2^k ≡ 1 [MOD m] ↔ orderOf (2 : ZMod m) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  simp

lemma order_not_dvd {m : ℕ} (large : 1 < m) (odd : Odd m) : ¬orderOf (2 : ZMod m) ∣ m := by
  intro hd
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ m := Nat.minFac_dvd m
  have three : 2 < p := by
    have ht := hp.two_le
    by_contra! h
    have htwo : p=2 := by omega
    obtain ⟨j,hj⟩ := htwo ▸ pd
    obtain ⟨i,hi⟩ := odd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have nonzero : (2 : ZMod p) ≠ 0 := by
    intro h
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  have dm := (congruence p m).mp (Nat.ModEq.of_dvd pd ((congruence m m).mpr hd))
  have dp := ZMod.orderOf_dvd_card_sub_one nonzero
  have cop : Nat.Coprime m (p-1) := Nat.coprime_of_lt_minFac (by omega) (by change p-1<p; omega)
  have unit := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop dm dp)
  have same : 2 ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff 2 1 p).mp (by simpa using unit)
  change 2%p = 1%p at same
  rw [Nat.mod_eq_of_lt three,Nat.mod_eq_of_lt (by omega : 1<p)] at same
  contradiction

lemma successor {m : ℕ} (large : 1 < m) (odd : Odd m) :
    let d := orderOf (2 : ZMod m); next m = d*(m/d+1)+1 := by
  let d := orderOf (2 : ZMod m)
  have dt : d ∣ m.totient := (congruence _ _).mp (Nat.ModEq.pow_totient odd.coprime_two_left)
  have pos := Nat.pos_of_dvd_of_pos dt (Nat.totient_pos.mpr odd.pos)
  have rem : 0 < m%d := by
    by_contra! zero
    exact order_not_dvd large odd (Nat.dvd_of_mod_eq_zero (by omega : m%d=0))
  have modlt := Nat.mod_lt m pos
  have decomp := Nat.mod_add_div m d
  change next m = d*(m/d+1)+1
  simp only [next,dif_pos odd]
  apply (Nat.find_eq_iff _).mpr
  constructor
  · refine ⟨by rw [Nat.mul_add,Nat.mul_one]; omega,?_⟩
    rw [Nat.add_sub_cancel,congruence]
    exact dvd_mul_right d _
  · rintro k small ⟨big,power⟩
    obtain ⟨t,ht⟩ := (congruence m (k-1)).mp power
    change k-1=d*t at ht
    have below : t ≤ m/d := by
      by_contra! above
      have lower : d*(m/d+1) ≤ d*t := Nat.mul_le_mul_left d above
      omega
    have := Nat.mul_le_mul_left d below
    omega

lemma even_successor {m : ℕ} (large : 1 < m) (odd : Odd m) :
    Even (next m) ↔ Odd (orderOf (2 : ZMod m)) ∧ Odd (m % orderOf (2 : ZMod m)) := by
  let d := orderOf (2 : ZMod m)
  have sumodd : ¬Even (m%d+d*(m/d)) := by rw [Nat.mod_add_div]; exact Nat.not_even_iff_odd.mpr odd
  rw [Nat.even_add,Nat.even_mul] at sumodd
  rw [successor large odd]
  change Even (d*(m/d+1)+1) ↔ Odd d ∧ Odd (m%d)
  simp only [Nat.even_add_one,Nat.even_mul,← Nat.not_even_iff_odd]
  tauto

lemma orbit_ge (m k : ℕ) : m ≤ next^[k] m := by
  have f (x : ℕ) : x ≤ next x := by
    unfold next
    split
    · generalize_proofs ex
      exact (Nat.find_spec ex).1.le
    · exact le_rfl
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (f _)

lemma at_one : next 1 = 2 := by
  simp only [next,dif_pos (show Odd 1 by decide)]
  apply (Nat.find_eq_iff _).mpr
  exact ⟨⟨by decide,by decide⟩,fun k hk h => by have := h.1; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306833.main := by
  classical
  intro escape descend c pos
  by_cases one : c=1
  · subst c
    exact ⟨1,by change Even (next 1); rw [at_one]; decide⟩
  by_contra! no
  let w (k : ℕ) := next^[k] c
  let d (k : ℕ) := orderOf (2 : ZMod (w k))
  have large (k : ℕ) : 1 < w k := lt_of_lt_of_le (by omega : 1<c) (orbit_ge c k)
  have odd (k : ℕ) : Odd (w k) := Nat.not_even_iff_odd.mp (no k)
  have bad (k : ℕ) (hk : Odd (d k)) : ¬Odd (w k % d k) := by
    intro good
    apply no (k+1)
    rw [Function.iterate_succ_apply']
    exact (even_successor (large k) (odd k)).mpr ⟨hk,good⟩
  have seen : ∃ k, Odd (d k) := by
    rcases Nat.even_or_odd (d 0) with ev | od
    · exact escape c (by omega) (odd 0) ev
    · exact ⟨0,od⟩
  let occurs (r : ℕ) := ∃ k, Odd (d k) ∧ w k % d k = r
  have existsRank : ∃ r, occurs r := by obtain ⟨k,hk⟩ := seen; exact ⟨_,k,hk,rfl⟩
  obtain ⟨k,hk,rank⟩ := Nat.find_spec existsRank
  obtain ⟨j,hj,gap⟩ := descend (w k) (large k) (odd k) hk (Nat.not_odd_iff_even.mp (bad k hk))
  have shift : next^[j] (w k) = w (j+k) := (Function.iterate_add_apply next j k c).symm
  rw [shift] at hj gap
  change Odd (d (j+k)) at hj
  change Odd (w (j+k)%d (j+k)) ∨ w (j+k)%d (j+k) < w k % d k at gap
  rcases gap with good | lower
  · exact bad (j+k) hj good
  · exact Nat.find_min existsRank (lower.trans_eq rank) ⟨j+k,hj,rfl⟩

end OMA.R_oeis_a306833_R1
