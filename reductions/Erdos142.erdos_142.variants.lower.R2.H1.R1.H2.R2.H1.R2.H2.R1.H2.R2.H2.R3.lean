import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3

/-- Explicit triple and mixed pair arc-kernel formula with two local slopes. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ) (P : ℕ) (hp : NeZero P), letI := hp
    ∀ (lo hi b : ℕ) (s₀ s₁ : ZMod P), N < P → 64 ≤ P → 0 < b →
      (let l := P/64
      let c (x : ℕ) := decide (x ∈ Icc lo hi)
      let r (x d : ℕ) :=
        let v := ((if c x then s₁ else s₀) * (d : ZMod P)).val
        min v (P-v)
      let w (x d : ℕ) := let y := x+d; let z := y+d
        if c x = c y then
          if c x = c z then P*(l-2*r x d) else l*(l-r x d)
        else if c x = c z then l*(l-r x (2*d)) else l*(l-r y d)
      P^2*b + (∑ p ∈ (A ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A), w p.1 p.2) ≤ P*A.card*l) →
      ∃ B ⊆ A, b ≤ B.card ∧
        ((B ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B).card = 0

/-- Literal registered witness problem on inputs missing the fixed-arc certificate. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    ¬ (∃ (P : ℕ) (hp : NeZero P), letI := hp
      N < P ∧ 64 ≤ P ∧ P ≤ 10000*(N+1) ∧
      ∃ lo hi b : ℕ, lo ≤ hi ∧ hi ≤ N+1 ∧ 0 < b ∧ b ≤ A.card ∧ A.card^3 ≤ N*b^2 ∧
      ∃ s₀ s₁ : ZMod P,
      let l := P/64
      let c (x : ℕ) := decide (x ∈ Icc lo hi)
      let r (x d : ℕ) :=
        let v := ((if c x then s₁ else s₀) * (d : ZMod P)).val
        min v (P-v)
      let w (x d : ℕ) := let y := x+d; let z := y+d
        if c x = c y then
          if c x = c z then P*(l-2*r x d) else l*(l-r x d)
        else if c x = c z then l*(l-r x (2*d)) else l*(l-r y d)
      P^2*b + (∑ p ∈ (A ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A), w p.1 p.2) ≤ P*A.card*l) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ d : Fin r → ℕ → ℕ, (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro h₁ h₂
  obtain ⟨L,hL⟩ := h₂
  refine ⟨max 1 L, ?_⟩
  intro N A hN hA hfree hflat htrip hsum
  by_cases h : ∃ (P : ℕ) (hp : NeZero P), letI := hp
      N < P ∧ 64 ≤ P ∧ P ≤ 10000*(N+1) ∧
      ∃ lo hi b : ℕ, lo ≤ hi ∧ hi ≤ N+1 ∧ 0 < b ∧ b ≤ A.card ∧ A.card^3 ≤ N*b^2 ∧
      ∃ s₀ s₁ : ZMod P,
      let l := P/64
      let c (x : ℕ) := decide (x ∈ Icc lo hi)
      let r (x d : ℕ) :=
        let v := ((if c x then s₁ else s₀) * (d : ZMod P)).val
        min v (P-v)
      let w (x d : ℕ) := let y := x+d; let z := y+d
        if c x = c y then
          if c x = c z then P*(l-2*r x d) else l*(l-r x d)
        else if c x = c z then l*(l-r x (2*d)) else l*(l-r y d)
      P^2*b + (∑ p ∈ (A ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A), w p.1 p.2) ≤ P*A.card*l
  · obtain ⟨P,hp,hNP,h64,_,lo,hi,b,_,_,hb,_,hsize,s₀,s₁,hcert⟩ := h
    let := hp
    obtain ⟨B,hBA,hbB,hzero⟩ := h₁ N A P hp lo hi b s₀ s₁ hNP h64 hb hcert
    let r : Fin 0 → ℕ → ℕ := fun u => Fin.elim0 u
    refine ⟨B,hBA,card_pos.mp (hb.trans_le hbB),1,0,0,by decide,by decide,
      r,fun u => Fin.elim0 u,?_⟩
    have hs : A.card^3 ≤ N*B.card^2 :=
      hsize.trans (Nat.mul_le_mul_left N (Nat.pow_le_pow_left hbB 2))
    simp only [pow_zero, Nat.mul_one, one_dvd, Fin.forall_fin_zero, and_true,
      hzero, Nat.add_zero]
    calc
      A.card^3 * B.card ≤ (N*B.card^2)*B.card := Nat.mul_le_mul_right _ hs
      _ = N*B.card^3 := by ring
      _ ≤ max 1 L * N * B.card^3 := by
        simpa using Nat.mul_le_mul_right (B.card^3)
          (Nat.mul_le_mul_right N (le_max_left 1 L))
  · obtain ⟨B,hBA,hBn,m,k,r,hm,hk,d,hd,hb⟩ :=
      hL N A hN hA hfree hflat htrip hsum h
    exact ⟨B,hBA,hBn,m,k,r,hm,hk,d,hd,
      hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_right 1 L)))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3
