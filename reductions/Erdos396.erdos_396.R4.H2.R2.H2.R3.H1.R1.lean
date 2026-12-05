import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1

open Finset

/-- In base q = p^h, discard multiples of q and numbers missing the digit
q-1. For large h the former have small density. For fixed h the latter
have density zero, by counting unrestricted strings in complete periods. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ K L : ℕ, 0 < L →
    ∃ h N : ℕ, 0 < h ∧ ∀ a T : ℕ, N ≤ T →
      ∃ E : Finset ℕ, K * E.card ≤ T ∧ ∀ z < L*T, z ∉ E →
        let m := a + z + 1
        let q := p^h
        ¬ q ∣ m ∧ ∃ j : ℕ, m / q^j % q = q-1

/-- A maximal base-p^h digit supplies h carries in doubling, enough to
cancel the p-part of a denominator whose valuation is less than h. -/
def H2 : Prop := ∀ p h m j : ℕ, p.Prime → 0 < h → 0 < m →
    ¬ p^h ∣ m → m / (p^h)^j % (p^h) = p^h-1 →
    ¬ p ∣ m / Nat.gcd m m.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3.H1 := by
  intro digits cancel B L hL
  have sieve (b K : ℕ) : ∃ N : ℕ, ∀ a T : ℕ, N ≤ T →
      ∃ E : Finset ℕ, K * E.card ≤ T ∧ ∀ z < L*T, z ∉ E →
        ∀ p : ℕ, p.Prime → p ≤ b →
          ¬ p ∣ (a+z+1) / Nat.gcd (a+z+1) (a+z+1).centralBinom := by
    induction b generalizing K with
    | zero =>
      refine ⟨0, fun a T _ => ⟨∅, by simp, ?_⟩⟩
      intro z hz he p hp h
      have := hp.pos
      omega
    | succ b ih =>
      by_cases hb : (b+1).Prime
      · obtain ⟨M, prev⟩ := ih (2*K)
        obtain ⟨h,N,hh,next⟩ := digits (b+1) hb (2*K) L hL
        refine ⟨max M N, ?_⟩
        intro a T hT
        obtain ⟨E,hE,good⟩ := prev a T ((le_max_left _ _).trans hT)
        obtain ⟨F,hF,block⟩ := next a T ((le_max_right _ _).trans hT)
        refine ⟨E ∪ F, ?_, ?_⟩
        · have hc := Nat.mul_le_mul_left K (card_union_le E F)
          rw [Nat.mul_add] at hc
          rw [Nat.mul_assoc] at hE hF
          omega
        · intro z hz he p hp hpb
          by_cases heq : p = b+1
          · subst p
            obtain ⟨hd,j,hj⟩ := block z hz (fun h => he (mem_union_right _ h))
            exact cancel _ _ _ j hb hh (by omega) hd hj
          · exact good z hz (fun h => he (mem_union_left _ h)) p hp (by omega)
      · obtain ⟨M,prev⟩ := ih K
        refine ⟨M, ?_⟩
        intro a T hT
        obtain ⟨E,hE,good⟩ := prev a T hT
        refine ⟨E,hE,?_⟩
        intro z hz he p hp hpb
        have hne : p ≠ b+1 := fun h => hb (h ▸ hp)
        exact good z hz he p hp (by omega)
  obtain ⟨N,s⟩ := sieve B 2
  refine ⟨N, ?_⟩
  intro a T hT
  obtain ⟨E,hE,good⟩ := s a T hT
  refine ⟨E,hE,?_⟩
  intro z hz he
  by_contra hc
  obtain ⟨p,hp,hd,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact good z hz he p hp (hp.dvd_factorial.mp hf) hd

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1
