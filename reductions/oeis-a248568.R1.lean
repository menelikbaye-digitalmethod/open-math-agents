import OMAStatements.S_oeis_a248568

namespace OMA.R_oeis_a248568_R1

/-- Goldbach restricted to successors of odd composites. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

/-- A prime midpoint whose double minus one is composite admits a nonconstant
three-term progression of primes centered at it. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ¬ (2*p-1).Prime →
  ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u+v=2*p

lemma from_pair {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (sum : p+q=n+1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n*(n-1) ∧ Nat.totient (m+n) ∣ m := by
  have pp := hp.two_le
  have qq := hq.two_le
  have ps : p-1+1=p := by omega
  have qs : q-1+1=q := by omega
  refine ⟨(p-1)*(q-1),Nat.mul_pos (by omega) (by omega),
    Nat.mul_le_mul (by omega) (by omega),?_⟩
  have eq : (p-1)*(q-1)+n=p*q := by
    calc
      _ = (p-1)*(q-1)+((p-1)+(q-1)+1) := by congr 1 <;> omega
      _ = ((p-1)+1)*((q-1)+1) := by ring
      _ = _ := by rw [ps,qs]
  rw [eq,Nat.totient_mul ((Nat.coprime_primes hp hq).2 different),
    Nat.totient_prime hp,Nat.totient_prime hq]

lemma lift_double {m n : ℕ} (h : Nat.totient (m+n) ∣ m) :
    Nat.totient (2*m+2*n) ∣ 2*m := by
  rw [← Nat.mul_add]
  rcases Nat.even_or_odd (m+n) with he|ho
  · rw [Nat.totient_two_mul_of_even he]
    exact Nat.mul_dvd_mul_left 2 h
  · rw [Nat.totient_two_mul_of_odd ho]
    exact h.trans (dvd_mul_left _ _)

lemma bounded (g : H1) (diagonal : H2) (n : ℕ) (hn : 1 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n*(n-1) ∧ Nat.totient (m+n) ∣ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · refine ⟨n*(n-1),Nat.mul_pos (by omega) (by omega),le_rfl,?_⟩
      have hs : n-1+1=n := by omega
      rw [show n*(n-1)+n=n*n by nlinarith [congrArg (n*·) hs],
        Nat.totient_mul_of_prime_of_dvd hp dvd_rfl,Nat.totient_prime hp]
    rcases Nat.even_or_odd n with ⟨k,hk⟩|ho
    · have e : n=2*k := by omega
      have k2 : 1 < k := by
        by_contra! le
        have : n=2 := by omega
        exact hp (this ▸ Nat.prime_two)
      obtain ⟨m,hm,le,dvd⟩ := ih k (by omega) k2
      rw [e]
      exact ⟨2*m,by omega,le_trans (Nat.mul_le_mul_left 2 le)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)),lift_double dvd⟩
    · obtain ⟨p,q,pp,qq,sum⟩ := g n hn ho hp
      by_cases same : p=q
      · subst q
        have e : n=2*p-1 := by omega
        obtain ⟨u,v,hu,hv,lt,h⟩ := diagonal p pp (e ▸ hp)
        exact from_pair hu hv lt.ne (by omega)
      · exact from_pair pp qq same sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248568.main := by
  intro goldbach diagonal
  refine ⟨?_,bounded goldbach diagonal⟩
  intro n hn
  by_cases one : n=1
  · subst n
    exact ⟨1,by decide,by decide⟩
  obtain ⟨m,hm,_,hd⟩ := bounded goldbach diagonal n (by omega)
  exact ⟨m,hm,hd⟩

end OMA.R_oeis_a248568_R1
