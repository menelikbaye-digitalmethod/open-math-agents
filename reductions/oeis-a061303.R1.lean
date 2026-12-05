import OMAStatements.S_oeis_a061303

namespace OMA.R_oeis_a061303_R1
open OMA.S_oeis_a061303

private theorem leastNext {s : ℕ} (hs : s.Prime) :
    (nextPrime1 s).Prime ∧ nextPrime1 s % s = 1 ∧
    ∀ x : ℕ, x.Prime → x % s = 1 → nextPrime1 s ≤ x := by
  obtain ⟨z,hz,_,hzmod⟩ := Nat.exists_prime_gt_modEq_one 0 hs.ne_zero
  have nz : ({x : ℕ | x.Prime ∧ x%s=1} : Set ℕ).Nonempty :=
    ⟨z,hz,(show z%s = 1%s from hzmod).trans (Nat.mod_eq_of_lt hs.one_lt)⟩
  have mem := Nat.sInf_mem nz
  exact ⟨mem.1,mem.2,fun x hx h => Nat.sInf_le (show x ∈ {u : ℕ | u.Prime ∧ u%s=1} from ⟨hx,h⟩)⟩

/-- For each small prime there is a progression prime before the square of the modulus. -/
private theorem smallWitness {p : ℕ} (hp : p.Prime) (hb : p < 128) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ (p*a+1).Prime := by
  let ws : List ℕ := [0, 0, 1, 2, 0, 2, 0, 4, 0, 0, 0, 2, 0, 4, 0, 0, 0, 6, 0, 10, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 10, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 12, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 8, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 10, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
  have cert : ∀ x : Fin 128, x.val.Prime → let a := ws.getD x.val 0;
      0 < a ∧ a < x.val ∧ (x.val*a+1).Prime := by decide +kernel
  exact ⟨_,cert ⟨p,hb⟩ hp⟩

private theorem concatenate (p i j : ℕ) : chain p (i+j) = chain (chain p i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg nextPrime1 ih

private theorem tailSubset {p q i : ℕ} (e : p = chain q i) : S p ⊆ S q := by
  rintro _ ⟨j,rfl⟩
  exact ⟨i+j, by rw [concatenate,← e]⟩

/-- Nearby large prime moduli must have an earlier progression prime before any common candidate. -/
def H1 : Prop := ∀ p q t : ℕ, 128 ≤ p → p.Prime → q.Prime → p < q → q ≤ 2*p →
    0 < t → t % 2 = 0 → (p*q*t+1).Prime →
    ∃ z : ℕ, z.Prime ∧ z < p*q*t+1 ∧ (z%p = 1 ∨ z%q = 1)

/-- The same earlier-prime criterion for moduli separated by a factor exceeding two. -/
def H2 : Prop := ∀ p q t : ℕ, 128 ≤ p → p.Prime → q.Prime → 2*p < q →
    0 < t → t % 2 = 0 → (p*q*t+1).Prime →
    ∃ z : ℕ, z.Prime ∧ z < p*q*t+1 ∧ (z%p = 1 ∨ z%q = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061303.main := by
  intro close far
  have different {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
      nextPrime1 p ≠ nextPrime1 q := by
    intro same
    let r := nextPrime1 p
    obtain ⟨hr,rp,minp⟩ := leastNext hp
    obtain ⟨_,rq,minq⟩ := leastNext hq
    change r.Prime at hr
    change r%p=1 at rp
    rw [← same] at rq minq
    change r%q=1 at rq
    have rpos := hr.two_le
    have pd : p ∣ r-1 := (Nat.modEq_iff_dvd' (show 1 ≤ r by omega)).mp
      (show 1 ≡ r [MOD p] from (Nat.mod_eq_of_lt hp.one_lt).trans rp.symm)
    have qd : q ∣ r-1 := (Nat.modEq_iff_dvd' (show 1 ≤ r by omega)).mp
      (show 1 ≡ r [MOD q] from (Nat.mod_eq_of_lt hq.one_lt).trans rq.symm)
    obtain ⟨t,ht⟩ := ((Nat.coprime_primes hp hq).mpr lt.ne).mul_dvd_of_dvd_of_dvd pd qd
    have form : r = p*q*t+1 := by omega
    have tpos : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at form; omega)
    have lb : p*q ≤ p*q*t := Nat.le_mul_of_pos_right _ tpos
    by_cases small : p < 128
    · obtain ⟨a,_,ha,prime⟩ := smallWitness hp small
      have modp : (p*a+1)%p = 1 := by simp [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
      have upper := minp _ prime modp
      change r ≤ p*a+1 at upper
      have less := Nat.mul_lt_mul_of_pos_left (ha.trans lt) hp.pos
      omega
    · have pp := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have qq := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      have pq : (p*q)%2 = 1 := by rw [Nat.mul_mod, pp, qq]
      have rlarge : 2 < r := by nlinarith only [form,lb,lt,Nat.le_of_not_lt small]
      have rr := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      have parity : t % 2 = 0 := by
        rw [form, Nat.add_mod, Nat.mul_mod (p*q) t, pq] at rr
        simp at rr
        omega
      have pr : (p*q*t+1).Prime := form ▸ hr
      have earlier : ∃ z : ℕ, z.Prime ∧ z < p*q*t+1 ∧ (z%p=1 ∨ z%q=1) := by
        by_cases near : q ≤ 2*p
        · exact close p q t (by omega) hp hq lt near tpos parity pr
        · exact far p q t (by omega) hp hq (by omega) tpos parity pr
      obtain ⟨z,hz,hzlt,hzmod|hzmod⟩ := earlier
      · exact (not_lt_of_ge (minp _ hz hzmod)) (by change z < r; rw [form]; exact hzlt)
      · exact (not_lt_of_ge (minq _ hz hzmod)) (by change z < r; rw [form]; exact hzlt)
  have inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : nextPrime1 p = nextPrime1 q) : p=q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · exact (different hp hq lt h).elim
    · exact eq
    · exact (different hq hp gt h.symm).elim
  have primes {p : ℕ} (hp : p.Prime) (i : ℕ) : (chain p i).Prime := by
    induction i with
    | zero => exact hp
    | succ i ih => exact (leastNext ih).1
  intro p q hp hq
  by_cases hdis : Disjoint (S p) (S q)
  · exact Or.inl hdis
  · right
    obtain ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩ := Set.not_disjoint_iff.mp hdis
    have comparable (a b : ℕ) (eqn : chain p a = chain q b) : S p ⊆ S q ∨ S q ⊆ S p := by
      induction a generalizing b with
      | zero => exact Or.inl (tailSubset eqn)
      | succ a ih =>
        cases b with
        | zero => exact Or.inr (tailSubset eqn.symm)
        | succ b => exact ih b (inj (primes hp a) (primes hq b) eqn)
    exact comparable i j (hi.trans hj.symm)

end OMA.R_oeis_a061303_R1
