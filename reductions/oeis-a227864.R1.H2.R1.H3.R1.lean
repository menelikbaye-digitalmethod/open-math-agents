import OMAReductions.R_oeis_a227864_R1_H2_R1
import Mathlib

/-! Reduce the coprime norm case to two ordinary integer progressions and two Diophantine classifications. -/

namespace OMA.R_oeis_a227864_R1_H2_R1_H3_R1

open OMA.S_oeis_a227864

/-- Integer cube complements to a factor of three. -/
def H1 : Prop :=
  ∀ x v : ℕ, 3*v^3=2*x^2+1 → v=1 ∧ x=1

/-- Integer fourth-power complements to a factor of three. -/
def H2 : Prop :=
  ∀ x v : ℕ, 3*v^4=2*x^2+1 → (v=1 ∧ x=1) ∨ (v=3 ∧ x=11)

/-- The progression with a known factor three and a second prime divisor. -/
def H3 : Prop :=
  ∀ t q : ℕ, let p:=6*t+5
    let c:=6*t^2+8*t+3
    2000<p → p.Prime → q.Prime → 11≤q → q∣c →
    (∀ v : ℕ, c≠v^3 ∧ c≠v^4) →
    (∀ B : ℕ, p<B → B≤p^2 → ¬((p^2%B)*B+p^2/B).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

/-- The other progression has two ordinary prime divisors of 18t²+1, both at least eleven. -/
def H4 : Prop :=
  ∀ t q r : ℕ, let p:=6*t+1
    2000<p → p.Prime → q.Prime → r.Prime → q≠r → 11≤q → 11≤r →
    q∣18*t^2+1 → r∣18*t^2+1 →
    (∀ B : ℕ, p<B → B≤p^2 → ¬((p^2%B)*B+p^2/B).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

lemma large_factor {x q : ℕ} (prime : q.Prime) (div : q∣2*x^2+1) (three : q≠3) : 11≤q := by
  by_contra! bad
  have cases : q=2 ∨ q=5 ∨ q=7 := by interval_cases q <;> norm_num at *
  rcases cases with rfl|rfl|rfl
  · omega
  · have z:=(ZMod.natCast_eq_zero_iff _ 5).mpr div
    push_cast at z
    exact (by decide : ∀ X : ZMod 5, 2*X^2+1≠0) _ z
  · have z:=(ZMod.natCast_eq_zero_iff _ 7).mpr div
    push_cast at z
    exact (by decide : ∀ X : ZMod 7, 2*X^2+1≠0) _ z

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a227864_R1_H2_R1.H3 := by
  intro cube fourth minus plus z w real imag power le cop
  let x:=(z*w).im.toNat
  let p:=2*x+1
  change 2000<p → p.Prime → _ → _
  intro big prime failure
  change ∀ B : ℕ, p<B → B≤p^2 → ¬((p^2%B)*B+p^2/B).Prime at failure
  change ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime
  have xi : (x:ℤ)=(z*w).im:=Int.toNat_of_nonneg imag.le
  have norm : (z*w).norm=((2*x^2+1:ℕ):ℤ) := by
    rw [Zsqrtd.norm_def,real,←xi]; push_cast; ring
  have product:=congrArg Int.natAbs norm
  rw [Zsqrtd.norm_mul,Int.natAbs_mul,Int.natAbs_natCast] at product
  have above:=power.one_lt
  obtain ⟨q,qp,dq⟩:=Nat.exists_prime_and_dvd (show z.norm.natAbs≠1 by omega)
  obtain ⟨r,rp,dr⟩:=Nat.exists_prime_and_dvd (show w.norm.natAbs≠1 by omega)
  have ne : q≠r := by
    rintro rfl
    have common:=Nat.dvd_gcd dq dr
    rw [cop.gcd_eq_one] at common
    exact qp.ne_one (Nat.dvd_one.mp common)
  have qh : q∣2*x^2+1 := product ▸ dvd_mul_of_dvd_left dq _
  have rh : r∣2*x^2+1 := product ▸ dvd_mul_of_dvd_right dr _
  let t:=x/3
  have rem : x%3=0 ∨ x%3=2 := by
    by_contra! bad
    have div : 3∣p := by dsimp [p]; omega
    have v:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp div
    omega
  rcases rem with zero|two
  · have xt : x=3*t := by dsimp [t]; omega
    have pp : p=6*t+1 := by dsimp [p]; omega
    have hn : 2*x^2+1=18*t^2+1 := by rw [xt]; ring
    have unit : ¬3∣2*x^2+1 := by rw [hn]; omega
    have ql:=large_factor qp qh (fun e => unit (e ▸ qh))
    have rl:=large_factor rp rh (fun e => unit (e ▸ rh))
    rw [pp] at big prime failure ⊢
    exact plus t q r big prime qp rp ne ql rl (hn ▸ qh) (hn ▸ rh) failure
  · have xt : x=3*t+2 := by dsimp [t]; omega
    have pp : p=6*t+5 := by dsimp [p]; omega
    let c:=6*t^2+8*t+3
    have hn : 2*x^2+1=3*c := by rw [xt]; dsimp [c]; ring
    obtain ⟨s,sp,sh,ns⟩ : ∃ s : ℕ, s.Prime ∧ s∣2*x^2+1 ∧ s≠3 := by
      by_cases qr : q=3
      · exact ⟨r,rp,rh,by omega⟩
      · exact ⟨q,qp,qh,qr⟩
    have sc : s∣c := (sp.dvd_mul.mp (hn ▸ sh)).resolve_left fun h => ns ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp h)
    have obs (v : ℕ) : c≠v^3 ∧ c≠v^4 := by
      constructor
      · intro h
        have h' := cube x v (by rw [←h]; exact hn.symm)
        dsimp [p] at big
        omega
      · intro h
        have h' := fourth x v (by rw [←h]; exact hn.symm)
        dsimp [p] at big
        rcases h' with h'|h' <;> omega
    rw [pp] at big prime failure ⊢
    exact minus t s big prime sp (large_factor sp sh ns) sc obs failure

end OMA.R_oeis_a227864_R1_H2_R1_H3_R1
