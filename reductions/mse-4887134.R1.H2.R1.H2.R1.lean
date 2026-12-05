import OMAReductions.R_mse_4887134_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
/-!
For even k, every prime divisor of 3·2^k+1 is 1 modulo 3. If it is a proper
divisor and 2^j divides p−1, then j≤1 or 3j+2≤k. Combining this bound with
Euler's theorem on each prime power shows that a composite passing the original
test already passes the short test with (k−2)/3 squarings.
-/
namespace OMA.R_mse_4887134_R1_H2_R1_H2_R1

def H1 : Prop := ∀ k j p : ℕ, 0<k → k%2=0 → p.Prime → p∣3*2^k+1 →
  p<3*2^k+1 → 2^j∣p-1 → j≤1 ∨ 3*j+2≤k

def H2 : Prop := ∀ k : ℕ, 6≤k → k%2=0 → k%18≠14 → k%36≠28 →
  2^(3*2^((k-2)/3)) ≡ 1 [MOD 3*2^k+1] → (3*2^k+1).Prime

theorem lower_exponent {k : ℕ} (hk : 0<k) (evenk : k%2=0)
    (h : 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]) (composite : ¬(3*2^k+1).Prime) : 6≤k := by
  by_contra! small
  rcases (show k=2 ∨ k=4 by omega) with rfl|rfl
  · exact composite (by decide)
  · exact (by decide : ¬(2^(3*2^4) ≡ 1 [MOD 3*2^4+1])) h

theorem full_restriction (rank : H1) {k : ℕ} (hk : 0<k) (evenk : k%2=0)
    (h : 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]) (composite : ¬(3*2^k+1).Prime) :
    2^(3*2^((k-2)/3)) ≡ 1 [MOD 3*2^k+1] := by
  have enough := lower_exponent hk evenk h composite
  let N := 3*2^k+1
  let lim := (k-2)/3
  let val := 2^(3*2^lim)
  have one : 1≤val := Nat.one_le_pow _ _ (by decide)
  change val≡1 [MOD N]
  symm
  apply (Nat.modEq_iff_dvd' one).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ N).mpr
  intro p b pp hd
  rcases b with _|e
  · simp
  let Q := p^(e+1)
  have pd : p∣N := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hd
  have proper : p<N := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) pd) (fun eq=>composite (show N.Prime from eq ▸ pp))
  have p2 : p≠2 := by
    intro eq; subst p
    have ev : 2∣3*2^k := dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right ev).mp pd)
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr p2.symm
  have castmod {a l : ℕ} (H : a^l≡1 [MOD Q]) : (a : ZMod Q)^l=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (a^l) 1 Q).mpr H
  have ferm : (8:ZMod Q)^(2^k)=1 := by
    have az := castmod (a:=2) (h.of_dvd hd)
    rw [pow_mul] at az
    norm_num at az ⊢
    exact az
  have od := orderOf_dvd_of_pow_eq_one ferm
  obtain ⟨j,jk,oj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp od
  have eight : Nat.Coprime 8 Q := (cop.pow_left 3).pow_right _
  have euler := orderOf_dvd_of_pow_eq_one (castmod (Nat.ModEq.pow_totient eight))
  change orderOf (8:ZMod Q) ∣ (p^(e+1)).totient at euler
  rw [oj,Nat.totient_prime_pow_succ pp] at euler
  have cp : Nat.Coprime (2^j) (p^e) := (cop.pow_left j).pow_right e
  have jp : 2^j∣p-1 := cp.dvd_of_dvd_mul_left euler
  have alt := rank k j p hk evenk pp pd proper jp
  have jl : j≤lim := by dsimp [lim]; omega
  have result : (8:ZMod Q)^(2^lim)=1 := orderOf_dvd_iff_pow_eq_one.mp
    (oj ▸ pow_dvd_pow 2 jl)
  have castval : (val : ZMod Q)=1 := by
    dsimp [val]; rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    norm_num
    exact result
  have out : val≡1 [MOD Q] := (ZMod.natCast_eq_natCast_iff val 1 Q).mp (by simpa using castval)
  exact (Nat.modEq_iff_dvd' one).mp out.symm

theorem main : H1 → H2 → OMA.R_mse_4887134_R1_H2_R1.H2 := by
  intro rank short k hk evenk r18 r36 pass
  by_contra composite
  exact composite (short k (lower_exponent hk evenk pass composite) evenk r18 r36
    (full_restriction rank hk evenk pass composite))

end OMA.R_mse_4887134_R1_H2_R1_H2_R1
