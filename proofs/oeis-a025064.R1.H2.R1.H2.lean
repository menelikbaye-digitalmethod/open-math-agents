import OMAReductions.R_oeis_a025064_R1_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

/-!
A direct proof of the even classification in Kani, Corollary 14, in the
representation convention of A025064.

The factor criterion and two elementary residue classes also appear in the
previous merged proof by Szymon Prajs. For the square-factor case, n = p²q with q ≡ 2 mod 4,
use the unordered triple (p, p² − p, q + 1 − p) if q ≥ p. If p = q + 1 the
triple is (p − 3, 6, (p − 2)² + 2). In the remaining case use modulus q + 1.
-/

namespace OMA.A025064Even

open OMA.S_oeis_a025064

private theorem unordered {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn : n = a*b+b*c+a*c) :
    Representable n := by
  rcases lt_or_gt_of_ne hab with h | h <;>
    rcases lt_or_gt_of_ne hac with j | j <;> rcases lt_or_gt_of_ne hbc with k | k <;>
    first
    | exact ⟨a,b,c,ha,by omega,by omega,hn⟩
    | exact ⟨a,c,b,ha,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨b,a,c,hb,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨b,c,a,hb,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨c,a,b,hc,by omega,by omega,by rw [hn]; ring⟩
    | exact ⟨c,b,a,hc,by omega,by omega,by rw [hn]; ring⟩

private theorem factor {n a d : ℕ} (ha : 0 < a) (hle : 2*a < d)
    (hd : d ∣ n + a^2) (hsize : d*d < n + a^2) : Representable n := by
  obtain ⟨q,hq⟩ := hd
  have hlt : d < q := Nat.lt_of_mul_lt_mul_left (hq ▸ hsize)
  obtain ⟨b,rfl⟩ : ∃ b, d = a + b := ⟨d-a,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, q = a + c := ⟨q-a,by omega⟩
  refine ⟨a,b,c,ha,by omega,by omega,?_⟩
  rw [show (a+b)*(a+c) = a*b+b*c+a*c+a^2 by ring] at hq
  omega

private theorem residue {p d : ℕ} (hd : 1 < d) (hdodd : d % 2 = 1)
    (hp : ¬ d ∣ p) :
    ∃ a : ℕ, 0 < a ∧ 2*a < d ∧ (a : ZMod d)^2 = (p : ZMod d)^2 := by
  let r := p % d
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hp (Nat.dvd_of_mod_eq_zero h)
  have hrd : r < d := Nat.mod_lt _ (by omega)
  have hcast : (r : ZMod d) = (p : ZMod d) := ZMod.natCast_mod p d
  by_cases h : 2*r < d
  · exact ⟨r,hr0,h,by rw [hcast]⟩
  · let a := d-r
    have e : a+r = d := by dsimp [a]; omega
    have hsum : (a : ZMod d)+(r : ZMod d) = 0 := by
      rw [← Nat.cast_add, e, ZMod.natCast_self]
    refine ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,?_⟩
    rw [← hcast]
    linear_combination ((a : ZMod d)-r)*hsum

private theorem odd_square_mod_four {p : ℕ} (ho : p%2=1) : p^2%4=1 := by
  rw [pow_two,Nat.mul_mod]
  rcases (show p%4=1 ∨ p%4=3 by omega) with h | h <;> simp [h]

private theorem square_factor {p q : ℕ} (hp : p.Prime) (hpo : p % 2 = 1)
    (hq : q % 4 = 2) (hbig : 462 < p^2*q) : Representable (p^2*q) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hlarge : p ≤ q
  · obtain ⟨t,rfl⟩ : ∃ t, p=t+1 := ⟨p-1,by omega⟩
    have t₂ : 2 ≤ t := by omega
    obtain ⟨c,e⟩ : ∃ c, q=t+c := ⟨q-t,by omega⟩
    have hs := odd_square_mod_four hpo
    have hlt : t+1 < (t+1)*t := by
      have h := Nat.mul_le_mul_left (t+1) t₂
      omega
    refine unordered (a := t+1) (b := (t+1)*t) (c := c) (by omega) (by omega)
      (by omega) hlt.ne (by omega) ?_ ?_
    · intro hc
      have hq' : q+1=(t+1)^2 := by rw [e,← hc]; ring
      omega
    · rw [e]
      ring
  · by_cases adjacent : p = q+1
    · have hp5 : 5 ≤ p := by
        by_contra h
        have eq : p = 3 := by omega
        rw [eq,show q=2 by omega] at hbig
        norm_num at hbig
      obtain ⟨t, rfl⟩ : ∃ t, p=t+3 := ⟨p-3,by omega⟩
      obtain rfl : q=t+2 := by omega
      refine unordered (a := t) (b := 6) (c := t^2+2*t+3) (by omega) (by decide)
        (by positivity) (by omega) (by nlinarith) (by nlinarith) (by ring)
    · have hqp : q+1 < p := by omega
      have hdiv : ¬ q+1 ∣ p := by
        intro h
        rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
      obtain ⟨a,ha,ha2,hs⟩ := residue (d := q+1) (by omega) (by omega) hdiv
      have hq0 : (q : ZMod (q+1)) + 1 = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self (q+1)
      have hdz : ((p^2*q+a^2 : ℕ) : ZMod (q+1)) = 0 := by
        push_cast
        rw [hs]
        linear_combination ((p : ZMod (q+1))^2)*hq0
      have hsmall : (q+1)*(q+1) < p^2*q :=
        (Nat.mul_self_lt_mul_self hqp).trans_le
          (by rw [← pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
      exact factor ha ha2 ((ZMod.natCast_eq_zero_iff _ _).mp hdz) (by omega)

private theorem squarefree_of_nonrepr {q : ℕ} (hq : 462 < q) (hm : q%4=2)
    (h : ¬ Representable q) : Squarefree q := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  apply h
  obtain ⟨m,eq⟩ := hd
  rw [← pow_two] at eq
  have ho : p%2=1 := by
    rcases hp.eq_two_or_odd with e | e
    · rw [e] at eq
      omega
    · exact e
  have hsq := odd_square_mod_four ho
  have hm4 : m%4=2 := by
    rw [eq,Nat.mul_mod,hsq,one_mul,Nat.mod_mod] at hm
    exact hm
  rw [eq]
  exact square_factor hp ho hm4 (eq ▸ hq)

theorem main : OMA.R_oeis_a025064_R1_H2_R1.H2 := by
  intro n hn even no
  rcases (show n%4=2 ∨ n%8=4 ∨ n%16=0 ∨ n%16=8 by omega) with hm | hm | hm | hm
  · exact Or.inl ⟨hm,squarefree_of_nonrepr (by omega) hm no⟩
  · exact (no (factor (a:=2) (d:=8) (by decide) (by decide)
      ⟨(n+4)/8,by omega⟩ (by omega))).elim
  · exact (no (factor (a:=4) (d:=16) (by decide) (by decide)
      ⟨(n+16)/16,by omega⟩ (by omega))).elim
  · have eq : n=4*(n/4) := by omega
    have hq : n/4%4=2 := by omega
    refine Or.inr ⟨n/4,eq,hq,squarefree_of_nonrepr (by omega) hq ?_⟩
    rintro ⟨a,b,c,ha,hab,hbc,hrep⟩
    apply no
    exact ⟨2*a,2*b,2*c,by omega,by omega,by omega,by nth_rw 1 [eq,hrep]; ring⟩

end OMA.A025064Even

theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R1.H2 := OMA.A025064Even.main
