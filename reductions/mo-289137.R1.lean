import OMAStatements.S_mo_289137

/- If a prime r divides n and the cofactor is a prime gap, multiplying both
ends of the gap by r realizes n. Every even gap through 512 occurs. An odd
gap occurs exactly when its larger endpoint is two plus the gap. -/
namespace OMA.R_mo_289137_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem evenGaps : ∀ i : Fin 256, ∃ t : Fin 32,
    Nat.Prime t.val ∧ Nat.Prime (t.val + 2*(i.val+1)) := by decide +kernel

private theorem gap {d : ℕ} (h : (d % 2 = 0 ∧ 0 < d ∧ d ≤ 512) ∨ (d+2).Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a = b+d := by
  rcases h with ⟨he, hp, hb⟩ | prime
  · let i : Fin 256 := ⟨d/2-1, by omega⟩
    obtain ⟨t,ht,hq⟩ := evenGaps i
    have eqn : 2*(i.val+1) = d := by dsimp [i]; omega
    rw [eqn] at hq
    exact ⟨_,_,hq,ht,rfl⟩
  · exact ⟨_,2,prime,Nat.prime_two,by omega⟩

/-- Even positive determinants whose prime divisors give no certified gap. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n % 2 = 0 →
    (∀ r d : ℕ, r.Prime → n = r*d →
      ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)) →
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d

/-- For the remaining odd determinants one of the two products must be even. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n % 2 = 1 →
    (∀ r d : ℕ, r.Prime → n = r*d → ¬ (d+2).Prime) →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      ((n : ℤ) = 2*p-(q : ℤ)*r ∨ (n : ℤ) = (q : ℤ)*r-2*p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_289137.main := by
  intro h1 h2
  have positive (n : ℕ) : ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      (n : ℤ) = (a : ℤ)*b-(c : ℤ)*d := by
    by_cases zero : n = 0
    · exact ⟨2,2,2,2,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,by simp [zero]⟩
    by_cases easy : ∃ r d : ℕ, r.Prime ∧ n = r*d ∧
        ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime)
    · obtain ⟨r,d,hr,hn,hd⟩ := easy
      have pos : 0 < d := Nat.pos_of_ne_zero (fun e => zero (by simpa [e] using hn))
      obtain ⟨a,b,ha,hb,ab⟩ := gap (d := d) (hd.imp (fun h => ⟨h.1,pos,h.2⟩) id)
      exact ⟨r,a,r,b,hr,ha,hr,hb,by rw [hn,ab]; push_cast; ring⟩
    · have remn : ∀ r d : ℕ, r.Prime → n = r*d →
          ¬ ((d % 2 = 0 ∧ d ≤ 512) ∨ (d+2).Prime) :=
        fun r d hr hd h => easy ⟨r,d,hr,hd,h⟩
      by_cases even : n % 2 = 0
      · exact h1 n (by omega) even remn
      · obtain ⟨p,q,r,hp,hq,hr,h | h⟩ := h2 n (by omega) (by omega)
            (fun r d hr hd h => remn r d hr hd (Or.inr h))
        · exact ⟨2,p,q,r,Nat.prime_two,hp,hq,hr,h⟩
        · exact ⟨q,r,2,p,hq,hr,Nat.prime_two,hp,h⟩
  intro z
  cases z with
  | ofNat n => exact positive n
  | negSucc n =>
    obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := positive (n+1)
    exact ⟨c,d,a,b,hc,hd,ha,hb,by omega⟩

end OMA.R_mo_289137_R1
