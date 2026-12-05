import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1

/-!
# Two outer prime ranges on a common positive-density set

For r=k+1 shifts, take s=9r, m=max(2,r), X=16^(s*a) and
T=16^(m*(s+r)*a). Thus X=T^(9/(10m)). H1 gives a positive density of
indices surviving both p^(u+2)≤T and MT<Xp. H2 asks whether a positive
fraction of those specific indices survive the remaining bounded middle band
along arbitrarily large members of this family.

The medium-prime-divisor idea for the outermost primes is from
@PianothShaveck, note #366061. The quantitative estimates available for H1
use disjoint prime intervals, explicit Chebyshev bounds, CRT counting and the
low-digit sieve. The outstanding H2 concerns the middle range.
-/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
open Finset
open scoped Classical

-- Credit: @gdinsdale

/-- Positive density with simultaneous cofactor carries in both outer ranges. -/
def H1 : Prop := ∀ k : ℕ,
  let X (a : ℕ) := 16 ^ (9*(k+1)*a)
  let T (a : ℕ) := (16 ^ ((9*(k+1)+(k+1))*a)) ^ max 2 (k+1)
  let D := 4*(64*(9*(k+1)+(k+1))*(2*max 2 (k+1)+1))^(k+1)
  let carry (M t p : ℕ) := ∀ i ≤ k, p ∣ M*(t+1)-1-i →
    let q := (M*(t+1)-1-i)/p
    (q < p ∧ p ≤ 2*q) ∨ ∃ j ≥ 1, p^j ≤ 2*(q % p^j)
  let outer (u B M a : ℕ) := (range (T a)).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → (p^(u+2) ≤ T a ∨ M*T a < X a*p) → carry M t p)
  ∃ u ≥ 2, ∀ a B M : ℕ, 2 ≤ a → 3 ≤ B → k+1 ≤ B → k+1 < M → M ≤ X a →
    T a ≤ D*(outer u B M a).card

/-- A positive fraction of those outer survivors also handle the bounded middle. -/
def H2 : Prop := ∀ k : ℕ,
  let X (a : ℕ) := 16 ^ (9*(k+1)*a)
  let T (a : ℕ) := (16 ^ ((9*(k+1)+(k+1))*a)) ^ max 2 (k+1)
  let D := 4*(64*(9*(k+1)+(k+1))*(2*max 2 (k+1)+1))^(k+1)
  let carry (M t p : ℕ) := ∀ i ≤ k, p ∣ M*(t+1)-1-i →
    let q := (M*(t+1)-1-i)/p
    (q < p ∧ p ≤ 2*q) ∨ ∃ j ≥ 1, p^j ≤ 2*(q % p^j)
  let outer (u B M a : ℕ) := (range (T a)).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → (p^(u+2) ≤ T a ∨ M*T a < X a*p) → carry M t p)
  let middle (u B M a : ℕ) := (outer u B M a).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → T a < p^(u+2) → X a*p ≤ M*T a → carry M t p)
  ∀ v ≥ 2, ∃ u ≥ v, ∃ A : ℕ, 1 ≤ A ∧
    let C := D*A+2
    let B := 4*(k+1)*C
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∀ T₀ : ℕ, ∃ a ≥ 2, M ≤ X a ∧ T₀ ≤ T a ∧ (outer u B M a).card ≤ A*(middle u B M a).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro h1 h2 k
  let X (a : ℕ) := 16 ^ (9*(k+1)*a)
  let T (a : ℕ) := (16 ^ ((9*(k+1)+(k+1))*a)) ^ max 2 (k+1)
  let D := 4*(64*(9*(k+1)+(k+1))*(2*max 2 (k+1)+1))^(k+1)
  let carry (M t p : ℕ) := ∀ i ≤ k, p ∣ M*(t+1)-1-i →
    let q := (M*(t+1)-1-i)/p
    (q < p ∧ p ≤ 2*q) ∨ ∃ j ≥ 1, p^j ≤ 2*(q % p^j)
  let outer (u B M a : ℕ) := (range (T a)).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → (p^(u+2) ≤ T a ∨ M*T a < X a*p) → carry M t p)
  let middle (u B M a : ℕ) := (outer u B M a).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → T a < p^(u+2) → X a*p ≤ M*T a → carry M t p)
  obtain ⟨v,hv,houter⟩ := h1 k
  obtain ⟨u,hvu,A,_,hmid⟩ := h2 k v hv
  let C := D*A+2
  let B := 4*(k+1)*C
  have hC : 2 ≤ C := by dsimp [C]; omega
  have hB : 3 ≤ B := by dsimp [B]; nlinarith
  have hBr : k+1 ≤ B := by dsimp [B]; nlinarith
  refine ⟨C,hC,?_⟩
  intro M hM hs T₀
  obtain ⟨a,ha,hMX,hT₀,hm⟩ := hmid M hM hs T₀
  have hvouter := houter a B M ha hB hBr hM hMX
  have hsub : outer v B M a ⊆ outer u B M a := by
    intro t ht
    obtain ⟨htR,hgood⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨htR, fun p hp hBp hRange => hgood p hp hBp ?_⟩
    exact hRange.imp_left (fun hlo => (Nat.pow_le_pow_right hp.pos (by omega : v+2 ≤ u+2)).trans hlo)
  have ho := hvouter.trans (Nat.mul_le_mul_left D (card_le_card hsub))
  let S := middle u B M a
  let N := T a
  have hTpos : 0 < N := by dsimp [N,T]; positivity
  have hmid' : (outer u B M a).card ≤ A*S.card := hm
  have hcount : N ≤ (D*A)*S.card := (Nat.mul_assoc D A S.card).symm ▸
    ho.trans (Nat.mul_le_mul_left D hmid')
  have hSpos : 0 < S.card := by
    by_contra! hz
    have hzero : S.card = 0 := by omega
    rw [hzero,mul_zero] at hcount
    omega
  refine ⟨N,hT₀,S,?_,?_,?_⟩
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · dsimp [C]
    nlinarith
  · intro t ht p hp hBp _ i hi hdiv
    obtain ⟨hOuter,hMiddle⟩ := mem_filter.mp ht
    have hOutside := (mem_filter.mp hOuter).2
    by_cases hlo : p^(u+2) ≤ N
    · exact hOutside p hp hBp (Or.inl hlo) i hi hdiv
    by_cases hhi : M*N < X a*p
    · exact hOutside p hp hBp (Or.inr hhi) i hi hdiv
    · exact hMiddle p hp hBp (Nat.lt_of_not_ge hlo) (Nat.le_of_not_gt hhi) i hi hdiv

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
