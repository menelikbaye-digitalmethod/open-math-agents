import OMAReductions.R_oeis_a023887_R1_H2_R1

open scoped BigOperators

/-!
# Distinct prime base and geometric length in A023887

Credit: @Dolcruz

If gcd(n,m)=1, multiplication by m permutes the residues modulo n.
Modulo 1+b+...+b^(n-1), this proves that the same geometric sum
divides 1+b^m+...+(b^m)^(n-1). For b>1, n>=2 and m>1,
that divisor is greater than one and strictly smaller than the sum.
Apply this with b=q, n=e+1 and m=q^e.
-/

namespace OMA.A023887Nonexceptional

open OMA.R_oeis_a023887_R1_H2_R1

theorem geom_dvd_geom_pow {b n m : ℕ} (hb : 1 < b) (hn : 0 < n)
    (hcop : Nat.Coprime n m) : (∑ i ∈ Finset.range n, b ^ i) ∣ (∑ i ∈ Finset.range n, (b^m) ^ i) := by
  let D := (∑ i ∈ Finset.range n, b ^ i)
  have hD : 0 < D := lt_of_lt_of_le hn (length_le_geom (by omega))
  have : NeZero D := ⟨hD.ne'⟩
  let perm : Fin n → Fin n := fun i => ⟨(m*i.val)%n, Nat.mod_lt _ hn⟩
  have hinj : Function.Injective perm := by
    intro i j hij
    apply Fin.ext
    have h : m*i.val ≡ m*j.val [MOD n] := congrArg Fin.val hij
    have h' := Nat.ModEq.cancel_left_of_coprime hcop h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'
  have hbij : Function.Bijective perm := ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hsum0 : (∑ i ∈ Finset.range n, (b : ZMod D)^i) = 0 := by
    have hcast : (((∑ i ∈ Finset.range n, b ^ i) : ℕ) : ZMod D) = 0 := ZMod.natCast_self D
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  have hpow : (b : ZMod D)^n = 1 := by
    have h := geom_sum_mul (b : ZMod D) n
    rw [hsum0, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  change D ∣ (∑ i ∈ Finset.range n, (b^m) ^ i)
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_sum, Nat.cast_pow, ← pow_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin n, (b : ZMod D)^(m*i.val)) = ∑ i : Fin n, (b : ZMod D)^i.val := by
      apply Fintype.sum_bijective perm hbij
      intro i
      exact pow_eq_pow_mod _ hpow
    _ = 0 := by rw [Fin.sum_univ_eq_sum_range, hsum0]

theorem geom_lt_geom_pow {b n m : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (hm : 1 < m) :
    (∑ i ∈ Finset.range n, b ^ i) < (∑ i ∈ Finset.range n, (b^m) ^ i) := by
  have hbm : b < b^m := by simpa only [pow_one] using Nat.pow_lt_pow_right hb hm
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.pow_le_pow_left hbm.le i
  · exact ⟨1, Finset.mem_range.mpr hn, by simpa only [pow_one] using hbm⟩

theorem geom_pow_not_prime {b n m : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (hm : 1 < m)
    (hcop : Nat.Coprime n m) : ¬ ((∑ i ∈ Finset.range n, (b^m) ^ i)).Prime := by
  intro hprime
  have hd := geom_dvd_geom_pow hb (by omega) hcop
  have htwo : 2 ≤ (∑ i ∈ Finset.range n, b ^ i) := hn.trans (length_le_geom (by omega))
  have hlt := geom_lt_geom_pow hb hn hm
  rcases hprime.eq_one_or_self_of_dvd ((∑ i ∈ Finset.range n, b ^ i)) hd with h | h <;> omega

theorem nonexceptional : H1 := by
  intro q e hq he hlen hne
  rw [sigma_eq_geom q e hq]
  apply geom_pow_not_prime hq.one_lt (by omega)
  · exact lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (by omega) q)
  · apply Nat.Coprime.pow_right
    apply hlen.coprime_iff_not_dvd.mpr
    intro hd
    rcases hq.eq_one_or_self_of_dvd (e+1) hd with h | h
    · exact hlen.ne_one h
    · exact hne h.symm


end OMA.A023887Nonexceptional

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1.H1 :=
  OMA.A023887Nonexceptional.nonexceptional
