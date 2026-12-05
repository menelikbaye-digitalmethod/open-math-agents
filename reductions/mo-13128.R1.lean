import OMAStatements.S_mo_13128

/-!
Reduce the problem to determining the optimum on 1..N and recovering a
spectrum at a computably supplied feasible modulus. The bound M≤N follows
because every residue must contain a positive-weight spectral level.
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.R_mo_13128_R1

open OMA.S_mo_13128 Finset

open Finset Polynomial
/-- Each power-of-two block of the alternating evaluations has exact
2-adic valuation one below that of its length. -/
theorem alternating_dyadic (Q : ℤ[X]) (hd : ∀ x : ℤ, 2 ∣ Q.derivative.eval x)
    (hbase : Q.eval 0 - Q.eval 1 ≡ 1 [ZMOD 2]) (k : ℕ) :
    (∑ r ∈ range (2 ^ (k + 1)), (-1 : ℤ)^r * Q.eval (r : ℤ)) ≡
      2 ^ k [ZMOD 2 ^ (k+1)] := by
  induction k with
  | zero => simpa [sum_range_succ, sub_eq_add_neg] using hbase
  | succ k ih =>
    let L : ℕ := 2 ^ (k + 1)
    have hL : (L : ℤ) = 2 ^ k * 2 := by simp [L,pow_succ]
    have hsign : (-1 : ℤ) ^ L = 1 := by
      rw [show L = 2 * 2^k by simp [L,pow_succ,Nat.mul_comm],pow_mul]
      norm_num
    have hshift (r : ℕ) : Q.eval ((r : ℤ) + L) ≡ Q.eval r [ZMOD 2 * (L : ℤ)] := by
      obtain ⟨c,hc⟩ := Q.exists_mul_sq_add_linear_part_eq_eval_add (r : ℤ) L
      obtain ⟨b,hb⟩ := hd r
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(b + c * 2 ^ k),?_⟩
      rw [← hc,hb,hL]
      ring
    let A (r : ℕ) : ℤ := (-1)^r * Q.eval (r : ℤ)
    have ht (r : ℕ) : A (L + r) ≡ A r [ZMOD 2 * (L : ℤ)] := by
      simpa [A,pow_add,hsign,add_comm (L : ℤ)] using
        (hshift r).mul_left ((-1 : ℤ)^r)
    have hs : (∑ r ∈ range (L + L), A r) ≡
        2 * (∑ r ∈ range L, A r) [ZMOD 2 * (L : ℤ)] := by
      rw [sum_range_add]
      have hh := (Int.ModEq.refl (∑ r ∈ range L, A r) (n := 2 * (L : ℤ))).add
        (Int.ModEq.sum (s := range L) fun r _ => ht r)
      simpa only [two_mul] using hh
    have hi : 2 * (∑ r ∈ range L, A r) ≡
        2 * 2 ^ k [ZMOD 2 * (L : ℤ)] := by
      simpa [L,A] using (ih.mul_left' (c := 2))
    have hsize : 2 ^ (k + 1 + 1) = L + L := by simp [L,pow_succ, Nat.mul_two]
    have hz : (2 : ℤ) ^ (k+1+1) = 2 * (L : ℤ) := by simp [L,pow_succ,mul_comm]
    rw [hsize,hz,pow_succ]
    simpa [A,mul_comm] using hs.trans hi

/-- Positivity bounds the number of residue classes by the number of levels. -/
def H1 : Prop := ∀ N M : ℕ, 0 < N → Feasible N M → M ≤ N

/-- A computable choice of an optimal feasible modulus among the first N. -/
def H2 : Prop := ∃ f : ℕ → ℕ, Computable f ∧ ∀ N : ℕ, 0 < N →
  Feasible N (f N) ∧ ∀ m : ℕ, 0 < m → m ≤ N → Feasible N m → m ≤ f N

/-- Obtain a computable spectral witness given only a computable sequence
of feasible positive-size moduli. -/
def H3 : Prop := ∀ f : ℕ → ℕ, Computable f → (∀ N : ℕ, 0 < N → Feasible N (f N)) →
  ∃ spectra : ℕ → List ℕ, Computable spectra ∧
    ∀ N : ℕ, 0 < N → Valid N (spectra N) ∧ Balanced (spectra N) (f N)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_13128.main := by
  rintro bound ⟨f,hf,hopt⟩ hw
  obtain ⟨s,hs,hcert⟩ := hw f hf (fun N hN => (hopt N hN).1)
  refine ⟨fun N => (f N,s N), hf.pair hs, ?_⟩
  intro N hN
  refine ⟨(hcert N hN).1,(hcert N hN).2,?_⟩
  intro m hm
  obtain ⟨v,hv,hbal⟩ := hm
  exact (hopt N hN).2 m hbal.1 (bound N m hN ⟨v,hv,hbal⟩) ⟨v,hv,hbal⟩

end OMA.R_mo_13128_R1
