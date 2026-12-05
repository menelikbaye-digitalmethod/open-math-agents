import OMAStatements.S_oeis_a227576

namespace OMA.R_oeis_a227576_R1
open Nat (fib)

/-- For arbitrarily large primes k, at most one prime first occurs at index 3k. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3*k) → q ∣ fib (3*k) →
    (∀ i, 0 < i → i < 3*k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3*k → ¬ q ∣ fib i) → p=q

/-- For sufficiently large prime k, one primitive prime occurs to the first power. -/
def H2 : Prop := ∃ B : ℕ, ∀ k > B, k.Prime → ∃ p : ℕ, p.Prime ∧ p ∣ fib (3*k) ∧
    (∀ i, 0 < i → i < 3*k → ¬ p ∣ fib i) ∧ ¬ p^2 ∣ fib (3*k)

lemma fib_small_coprime {k : ℕ} (hp : k.Prime) {i : ℕ} (hi : 0 < i) (hlt : i < k) :
    (fib k).Coprime (fib i) := by
  change (fib k).gcd (fib i) = 1
  rw [← Nat.fib_gcd,(hp.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hi h))).gcd_eq_one]
  decide

lemma cofactor_exists {k : ℕ} (pk : k.Prime) (hk : 4 < k) :
    2*fib k ∣ fib (3*k) := by
  have cop : (fib k).Coprime 2 := fib_small_coprime pk (i:=3) (by decide) (by omega)
  apply cop.symm.mul_dvd_of_dvd_of_dvd
  · exact Nat.fib_dvd 3 _ (show 3 ∣ 3*k from dvd_mul_right _ _)
  · exact Nat.fib_dvd k _ (dvd_mul_left _ _)

lemma cofactor_odd {k m : ℕ} (pk : k.Prime) (hk : 4 < k)
    (eq : fib (3*k)=2*fib k*m) : ¬ 2 ∣ m := by
  have cop : k.Coprime 2 := pk.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd (by decide : 0<2) h).not_gt (by omega))
  have g : Nat.gcd (3*k) 6 = 3 := by
    change Nat.gcd (3*k) (3*2)=3
    rw [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  rintro ⟨x,hx⟩
  have h4 : 4 ∣ fib (3*k) := ⟨fib k*x,by rw [eq,hx]; ring⟩
  have shared := Nat.dvd_gcd h4 (by decide : 4 ∣ fib 6)
  rw [← Nat.fib_gcd,g] at shared
  exact (by decide : ¬ 4 ∣ fib 3) shared

/-- Tripling formula expressed using three consecutive Fibonacci numbers. -/
lemma triple (j : ℕ) : fib (3*(j+1)) =
    fib (j+1) * (3*fib j*fib (j+2)+2*fib (j+1)^2) := by
  have u : fib (3*(j+1)) = fib (2*j+2)*fib j + fib (2*j+3)*fib (j+1) := by
    rw [show 3*(j+1)=(2*j+2)+j+1 by ring,Nat.fib_add]
  have v : fib (2*j+2) = fib (j+1)*fib j + fib (j+2)*fib (j+1) := by
    rw [show 2*j+2=(j+1)+j+1 by ring,Nat.fib_add]
  have w : fib (2*j+3) = fib (j+1)*fib (j+1) + fib (j+2)*fib (j+2) := by
    rw [show 2*j+3=(j+1)+(j+1)+1 by ring,Nat.fib_add]
  rw [u,v,w,Nat.fib_add_two]
  ring

lemma no_shared {k m p : ℕ} (pk : k.Prime) (hk : 4 < k) (pp : p.Prime)
    (eq : fib (3*k)=2*fib k*m) (hm : p ∣ m) : ¬ p ∣ fib k := by
  intro hf
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have pos : 0 < fib (j+1) := Nat.fib_pos.mpr (by omega)
  have id : 3*fib j*fib (j+2)+2*fib (j+1)^2 = 2*m := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← triple,eq]; ring
  have hd : p ∣ 3*fib j*fib (j+2)+2*fib (j+1)^2 := id ▸ hm.mul_left 2
  have dsq : p ∣ 2*fib (j+1)^2 := (hf.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).mul_left 2
  have pre := (Nat.dvd_add_left dsq).mp hd
  have noPair {a b : ℕ} (c : a.Coprime b) (ha : p ∣ a) (hb : p ∣ b) : False := by
    have h := Nat.dvd_gcd ha hb
    rw [c.gcd_eq_one] at h
    exact pp.not_dvd_one h
  rcases pp.dvd_mul.mp pre with h | h
  · rcases pp.dvd_mul.mp h with h | h
    · exact noPair (fib_small_coprime pk (i:=4) (by decide) hk) hf (show p ∣ fib 4 from h)
    · exact noPair (Nat.fib_coprime_fib_succ j) h hf
  · exact noPair (Nat.fib_coprime_fib_succ (j+1)) hf h

lemma primitive {k m p : ℕ} (pk : k.Prime) (hk : 4 < k) (pp : p.Prime)
    (eq : fib (3*k)=2*fib k*m) (hm : p ∣ m) :
    ∀ i, 0 < i → i < 3*k → ¬ p ∣ fib i := by
  intro i hi hlt hf
  have top : p ∣ fib (3*k) := eq ▸ hm.mul_left _
  let g := i.gcd (3*k)
  have hg : g ∣ 3*k := Nat.gcd_dvd_right _ _
  have small : g < 3*k := lt_of_le_of_lt (Nat.le_of_dvd hi (Nat.gcd_dvd_left _ _)) hlt
  have common : p ∣ fib g := by simpa only [g,Nat.fib_gcd] using Nat.dvd_gcd hf top
  by_cases h : k ∣ g
  · obtain ⟨b,eb⟩ := h
    have db : b ∣ 3 := Nat.dvd_of_mul_dvd_mul_left pk.pos (by simpa [eb,mul_comm 3 k] using hg)
    rcases Nat.prime_three.eq_one_or_self_of_dvd b db with hb | hb
    · rw [eb,hb,mul_one] at common
      exact no_shared pk hk pp eq hm common
    · rw [eb,hb,mul_comm] at small
      omega
  · have cop := (pk.coprime_iff_not_dvd.mpr h).symm
    have dg : g ∣ 3 := cop.dvd_of_dvd_mul_right hg
    have pf := common.trans (Nat.fib_dvd g 3 dg)
    have e : p=2 := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp pf
    exact cofactor_odd pk hk eq (e ▸ hm)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227576.main := by
  rintro support ⟨B,simple⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k,hk,pk,unique⟩ := support (max 4 (max N B))
  have large : 4 < k := by omega
  obtain ⟨m,eq⟩ := cofactor_exists pk large
  obtain ⟨p,pp,top,first,noSquare⟩ := simple k (by omega) pk
  have dm : p ∣ m := by
    rw [eq] at top
    rcases pp.dvd_mul.mp top with h | h
    · rcases pp.dvd_mul.mp h with h | h
      · exact False.elim (first 3 (by decide) (by omega) h)
      · exact False.elim (first k pk.pos (by omega) h)
    · exact h
  obtain ⟨s,es⟩ := dm
  have unit : s=1 := by
    by_contra h
    let q := s.minFac
    have pq : q.Prime := Nat.minFac_prime h
    have dq : q ∣ m := es ▸ (Nat.minFac_dvd s).mul_left p
    have same := unique q p pq pp (eq ▸ dq.mul_left _) top (primitive pk large pq eq dq) first
    obtain ⟨v,ev⟩ := Nat.minFac_dvd s
    change s=q*v at ev
    apply noSquare
    exact ⟨2*fib k*v,by rw [eq,es,ev,same]; ring⟩
  have positive : 0 < 2*fib k := Nat.mul_pos (by decide) (Nat.fib_pos.mpr pk.pos)
  refine ⟨k,⟨⟨m,eq⟩,?_⟩,by omega⟩
  simpa [eq,Nat.mul_div_cancel_left _ positive,es,unit] using pp

end OMA.R_oeis_a227576_R1
