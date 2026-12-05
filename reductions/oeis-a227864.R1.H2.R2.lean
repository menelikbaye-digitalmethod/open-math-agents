import OMAReductions.R_oeis_a227864_R1
import Mathlib

/-! Recover a proper divisor from an upper reversal, or restrict to a balanced semiprime. -/

namespace OMA.R_oeis_a227864_R1_H2_R2

open OMA.S_oeis_a227864

/-- Classify a composite reversal at the half base by what the upper bases detect. -/
def H1 : Prop :=
  ∀ x : ℕ, let p := 2*x+1; let h := 2*x^2+1
    2000<p → p.Prime → ¬h.Prime →
    (∃ B : ℕ, p<B ∧ B≤p^2 ∧ 1<h.gcd (reversal B (p^2)) ∧ h.gcd (reversal B (p^2))<h) ∨
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ h=r*s ∧ h<r^3 ∧ h<s^3 ∧
      ¬IsSquare ((p:ZMod r)^4+4) ∧ ¬IsSquare ((p:ZMod s)^4+4)

/-- Produce a lower prime when a given upper base exposes a proper divisor of the half reversal. -/
def H2 : Prop :=
  ∀ x B : ℕ, let p := 2*x+1; let h := 2*x^2+1
    2000<p → p.Prime → p<B → B≤p^2 →
    1<h.gcd (reversal B (p^2)) → h.gcd (reversal B (p^2))<h →
    (∀ C : ℕ, p<C → C≤p^2 → ¬((p^2%C)*C+p^2/C).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

/-- Handle the two inert factors when every upper base misses every proper gcd. -/
def H3 : Prop :=
  ∀ x r s : ℕ, let p := 2*x+1; let h := 2*x^2+1
    2000<p → p.Prime → r.Prime → s.Prime → r≠s → h=r*s → h<r^3 → h<s^3 →
    ¬IsSquare ((p:ZMod r)^4+4) → ¬IsSquare ((p:ZMod s)^4+4) →
    (∀ B : ℕ, p<B → B≤p^2 → ¬(1<h.gcd (reversal B (p^2)) ∧ h.gcd (reversal B (p^2))<h)) →
    (∀ C : ℕ, p<C → C≤p^2 → ¬((p^2%C)*C+p^2/C).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

private lemma half_digits (x : ℕ) (large : 3≤x) :
    reversal (x+1) ((2*x+1)^2)=2*x^2+1 := by
  have eq : (2*x+1)^2=1+(x+1)*((x-3)+(x+1)*3) := by zify [large]; ring
  rw [eq,reversal,Nat.digits_add (x+1) (by omega) 1 _ (by omega) (Or.inl (by decide)),
    Nat.digits_add (x+1) (by omega) (x-3) 3 (by omega) (Or.inr (by decide)),
    Nat.digits_of_lt (x+1) 3 (by decide) (by omega)]
  simp [Nat.ofDigits_cons]
  zify [large]
  ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a227864_R1.H2 := by
  intro classify detect inert p big pp failure
  obtain ⟨x,hx⟩ := pp.odd_iff.mpr (by omega)
  rw [hx] at big pp failure ⊢
  by_cases prime : (2*x^2+1).Prime
  · exact ⟨x+1,by omega,by omega,(half_digits x (by omega)) ▸ prime⟩
  let p := 2*x+1
  let h := 2*x^2+1
  by_cases hit : ∃ B : ℕ, p<B ∧ B≤p^2 ∧ 1<h.gcd (reversal B (p^2)) ∧ h.gcd (reversal B (p^2))<h
  · obtain ⟨B,lo,hi,nontrivial,small⟩ := hit
    exact detect x B big pp lo hi nontrivial small failure
  rcases classify x big pp prime with yes | ⟨r,s,pr,ps,ne,prod,rb,sb,rn,sn⟩
  · exact (hit yes).elim
  exact inert x r s big pp pr ps ne prod rb sb rn sn
    (fun B lo hi both => hit ⟨B,lo,hi,both⟩) failure

end OMA.R_oeis_a227864_R1_H2_R2
