import OMAReductions.R_oeis_a228518_R1

/-!
A survivor of the scale-two test with index n congruent to 1 modulo 3
has 2n+1 equal to a repeatedly squared power of 3. Starting at n=40,
cycles modulo 49 and 169 supply an empty interval at scale 3 or 5.
In the two other residue classes, the remaining candidates either lie on three
quadratic families or satisfy an explicit simultaneous primality condition.
The converse lemmas verify that both residuals follow from the parent step.
-/

namespace CubicOrbit

private theorem reduce_iter (m x : ℕ) :
    (2*x*(x+1))%m = (2*(x%m)*(x%m+1))%m := by
  have h := (Nat.mod_modEq x m).symm
  exact (h.mul_left 2).mul (h.add_right 1)

private theorem twice_iter (m x : ℕ) (f : ℕ → ℕ) (hf : ∀ a, f a = 2*a*(a+1)) :
    f (f x)%m = f (f (x%m)%m)%m := by
  have H (a : ℕ) : f a%m=f (a%m)%m := by simpa only [hf] using reduce_iter m a
  exact (H (f x)).trans (congrArg (fun v => f v%m) (H x))

private theorem step_even (x : ℕ) (hx : x ∈ ([40,12,47] : List ℕ)) :
    (let v := 2*x*(x+1)%49; 2*v*(v+1)%49) ∈ ([40,12,47] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> decide

private theorem step_odd (x : ℕ) (hx : x ∈ ([4,69,160,17,121,30] : List ℕ)) :
    (let v := 2*x*(x+1)%169; 2*v*(v+1)%169) ∈ ([4,69,160,17,121,30] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem prime_factor_once {q d : ℕ} (hd : d.Prime) (hlt : d<q)
    (hdq : q%d=0) (hsq : q%(d*d)≠0) : ¬∃ p k : ℕ, p.Prime ∧ q=p^(2^k) := by
  intro ⟨p,k,hp,hq⟩
  have hdq' : d ∣ q := Nat.dvd_of_mod_eq_zero hdq
  rw [hq] at hdq'
  have hh : d ∣ p := hd.dvd_of_dvd_pow hdq'
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hd hp).mp hh
  cases k with
  | zero => simp at hq; omega
  | succ k =>
    have hn : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
    have hdd : d*d ∣ q := by rw [hq,←sq]; exact pow_dvd_pow d hn
    exact hsq (Nat.mod_eq_zero_of_dvd hdd)

private theorem lift_row {m x n p : ℕ} (h : x ≡ n [MOD m]) (r j : ℕ) (hp : p*p ∣ m)
    (hl : (r*x+j)%p=0 ∧ (r*x+j)%(p*p)≠0) :
    (r*n+j)%p=0 ∧ (r*n+j)%(p*p)≠0 := by
  have hq := (h.mul_left r).add_right j
  have hpp : (r*x+j)%(p*p) = (r*n+j)%(p*p) := hq.of_dvd hp
  have hp1 : (r*x+j)%p = (r*n+j)%p := hq.of_dvd (dvd_trans (dvd_mul_right _ _) hp)
  rw [←hpp,←hp1]; exact hl

private theorem gap3 {n : ℕ} (h40 : 40 ≤ n) (h13 : (3*n+1)%13=0 ∧ (3*n+1)%169≠0) (h2 : (3*n+2)%2=0 ∧ (3*n+2)%4≠0) : (∃ r : ℕ, 1<r ∧ ∀ q : ℕ, (∃ p e : ℕ, p.Prime ∧ q=p^(2^e)) → ¬(r*n<q ∧ q<r*(n+1))) := by
    refine ⟨3,by decide,?_⟩
    intro q hq hI
    rcases (show q=3*n+1 ∨ q=3*n+2 by clear h13 h2 hq h40; omega) with rfl|rfl
    · exact prime_factor_once (by decide : Nat.Prime 13) (by clear h13 h2 hI hq; omega) h13.1 h13.2 hq
    · exact prime_factor_once (by decide : Nat.Prime 2) (by clear h13 h2 hI hq; omega) h2.1 h2.2 hq

private theorem gap5 {n : ℕ} (h40 : 40 ≤ n) (h1 : (5*n+1)%3=0 ∧ (5*n+1)%9≠0) (h2 : (5*n+2)%2=0 ∧ (5*n+2)%4≠0) (h7 : (5*n+3)%7=0 ∧ (5*n+3)%49≠0) (h4 : (5*n+4)%3=0 ∧ (5*n+4)%9≠0) : (∃ r : ℕ, 1<r ∧ ∀ q : ℕ, (∃ p e : ℕ, p.Prime ∧ q=p^(2^e)) → ¬(r*n<q ∧ q<r*(n+1))) := by
    refine ⟨5,by decide,?_⟩
    intro q hq hI
    rcases (show q=5*n+1 ∨ q=5*n+2 ∨ q=5*n+3 ∨ q=5*n+4 by clear h1 h2 h7 h4 hq h40; omega) with rfl|rfl|rfl|rfl
    · exact prime_factor_once (by decide : Nat.Prime 3) (show 3<5*n+1 by clear h1 h2 h7 h4 hI hq; omega) h1.1 h1.2 hq
    · exact prime_factor_once (by decide : Nat.Prime 2) (show 2<5*n+2 by clear h1 h2 h7 h4 hI hq; omega) h2.1 h2.2 hq
    · exact prime_factor_once (by decide : Nat.Prime 7) (show 7<5*n+3 by clear h1 h2 h7 h4 hI hq; omega) h7.1 h7.2 hq
    · exact prime_factor_once (by decide : Nat.Prime 3) (show 3<5*n+4 by clear h1 h2 h7 h4 hI hq; omega) h4.1 h4.2 hq


set_option maxHeartbeats 1200000 in
/-- Every n>4 on the 2n+1=3^(2^k) branch has a gap at r=3 or r=5. -/
theorem gap_orbit (k n : ℕ) (hk : 2≤k) (hn : 2*n+1=3^(2^k)) :
    ∃ r : ℕ, 1<r ∧ ∀ q : ℕ, (∃ p e : ℕ, p.Prime ∧ q=p^(2^e)) → ¬(r*n<q ∧ q<r*(n+1)) := by
  let f (x : ℕ) := 2*x*(x+1)
  let g (i : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => f x) i
  have step (i : ℕ) : g (i+1) = f (g i) := rfl
  have st2 (i : ℕ) : g (i+2) = f (f (g i)) := rfl
  have spec (i : ℕ) : 2*g i+1=3^(2^i) := by
    induction i with
    | zero => decide
    | succ i hi =>
      rw [pow_succ (2:ℕ),pow_mul,←hi,step]
      dsimp [f]
      ring
  have ident : g k = n := by have := spec k; omega
  have big (i : ℕ) : 40 ≤ g (i+2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      change 40 ≤ 2 * g (i+2) * (g (i+2)+1)
      nlinarith
  have h40 : 40 ≤ n := by rw [←ident,show k=k-2+2 by omega]; exact big _
  have sm (i : ℕ) : g (i+1)%36=4 := by
    induction i with
    | zero => decide
    | succ i ih =>
      exact (reduce_iter 36 (g (i+1))).trans (by rw [ih])
  have hs : 4 ≡ n [MOD 36] := by rw [←ident,show k=k-1+1 by omega]; exact (sm _).symm
  have even (i : ℕ) : g (2*i+2)%49 ∈ ([40,12,47] : List ℕ) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 2*(i+1)+2=(2*i+2)+2 by omega,st2 (2*i+2),twice_iter 49 _ f (fun _ => rfl)]
      exact step_even _ ih
  have odd (i : ℕ) : g (2*i+1)%169 ∈ ([4,69,160,17,121,30] : List ℕ) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 2*(i+1)+1=(2*i+1)+2 by omega,st2 (2*i+1),twice_iter 169 _ f (fun _ => rfl)]
      exact step_odd _ ih
  by_cases hc : k%2=1
  · have hc' := odd (k/2)
    rw [show 2*(k/2)+1=k by omega,ident] at hc'
    have h13 : (3*n+1)%13=0 ∧ (3*n+1)%169≠0 := by
      apply lift_row (Nat.mod_modEq n 169) 3 1 (p := 13) (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with h|h|h|h|h|h <;> rw [h] <;> decide
    have h2 := lift_row hs 3 2 (p := 2) (by decide) (by decide)
    exact gap3 h40 h13 h2
  · have hc' := even ((k-2)/2)
    rw [show 2*((k-2)/2)+2=k by omega,ident] at hc'
    have h7 : (5*n+3)%7=0 ∧ (5*n+3)%49≠0 := by
      apply lift_row (Nat.mod_modEq n 49) 5 3 (p := 7) (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with h|h|h <;> rw [h] <;> decide
    have h1 := lift_row hs 5 1 (p := 3) (by decide) (by decide)
    have h2 := lift_row hs 5 2 (p := 2) (by decide) (by decide)
    have h4 := lift_row hs 5 4 (p := 3) (by decide) (by decide)
    exact gap5 h40 h1 h2 h7 h4

end CubicOrbit

namespace FermiDiracCases


theorem prime_or_square {q : ℕ} (hq : (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) q) : q.Prime ∨ IsSquare q := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  rcases k with _|k
  · simpa using Or.inl hp
  · right
    exact ⟨p^(2^k), by rw [pow_succ, pow_mul, pow_two]⟩

theorem forced_three_tower {n : ℕ} (hmod : n % 3 = 1) (h : (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) (2*n+1)) :
    ∃ k : ℕ, 2*n+1 = 3^(2^k) := by
  obtain ⟨p,k,hp,h⟩ := h
  have hd : 3 ∣ 2*n+1 := by omega
  rw [h] at hd
  have hp' := Nat.prime_three.dvd_of_dvd_pow hd
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hp'
  exact ⟨k, he ▸ h⟩

/-- Outside these quadratic families the first three prime-power tests in the parent
reduction force actual primes. Modulo 3 and parity select which linear forms can occur. -/
theorem prime_pattern_or_square (n : ℕ) (hn : 2 ≤ n)
    (h₂ : (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) (2*n+1)) (h₃ : (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) (3*n+1) ∨ (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) (3*n+2))
    (h₄ : (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) (4*n+1) ∨ (fun q : ℕ => ∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) (4*n+3)) :
    (IsSquare (2*n+1) ∨ IsSquare (3*n+1) ∨ IsSquare (4*n+1)) ∨
    ((2*n+1).Prime ∧
      (if n%2=0 then 3*n+1 else 3*n+2).Prime ∧
      n%3 ≠ 1 ∧ (if n%3=0 then 4*n+1 else 4*n+3).Prime) := by
  by_cases hs : IsSquare (2*n+1) ∨ IsSquare (3*n+1) ∨ IsSquare (4*n+1)
  · exact Or.inl hs
  right
  have p₂ := (prime_or_square h₂).resolve_right (fun h => hs (Or.inl h))
  have ns₃ : ¬ IsSquare (3*n+2) := by
    rintro ⟨x,hx⟩
    have h : (3*n+2)%3 = (x%3)*(x%3)%3 := by rw [hx, Nat.mul_mod]
    have ha : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    rcases ha with ha|ha|ha <;> rw [ha] at h <;> omega
  have ns₄ : ¬ IsSquare (4*n+3) := by
    rintro ⟨x,hx⟩
    have h : (4*n+3)%4 = (x%4)*(x%4)%4 := by rw [hx, Nat.mul_mod]
    have ha : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
    rcases ha with ha|ha|ha|ha <;> rw [ha] at h <;> omega
  have p₃ : (3*n+1).Prime ∨ (3*n+2).Prime := h₃.imp
    (fun h => (prime_or_square h).resolve_right (fun hi => hs (Or.inr (Or.inl hi))))
    (fun h => (prime_or_square h).resolve_right ns₃)
  have p₄ : (4*n+1).Prime ∨ (4*n+3).Prime := h₄.imp
    (fun h => (prime_or_square h).resolve_right (fun hi => hs (Or.inr (Or.inr hi))))
    (fun h => (prime_or_square h).resolve_right ns₄)
  have not₂ (p : ℕ) (hp : p.Prime) (hl : 2<p) : ¬ 2 ∣ p :=
    fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have not₃ (p : ℕ) (hp : p.Prime) (hl : 3<p) : ¬ 3 ∣ p :=
    fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have nmod : n%3 ≠ 1 := by
    intro h
    exact not₃ _ p₂ (by omega) (by omega)
  refine ⟨p₂, ?_, by omega, ?_⟩
  · split_ifs with h
    · exact p₃.resolve_right (fun hp => not₂ _ hp (by omega) (by omega))
    · exact p₃.resolve_left (fun hp => not₂ _ hp (by omega) (by omega))
  · split_ifs with h
    · exact p₄.resolve_right (fun hp => not₃ _ hp (by omega) (by omega))
    · have hr : n%3=2 := by omega
      exact p₄.resolve_left (fun hp => not₃ _ hp (by omega) (by omega))

end FermiDiracCases

namespace OMA.R_oeis_a228518_R1_H2_R1

/-- The remaining square cases are parametrized by a single square and one of three slopes. -/
def H1 : Prop := ∀ a ∈ ({2, 3, 4} : Finset ℕ), ∀ s n : ℕ,
    a*n+1 = s^2 → 0 < n → n ∉ ({1, 2, 3, 4, 5, 6, 9, 12, 14, 24, 56} : Finset ℕ) → n%3 ≠ 1 →
    (∃ p k : ℕ, p.Prime ∧ 2*n+1 = p ^ (2 ^ k)) →
    ((∃ p k : ℕ, p.Prime ∧ 3*n+1 = p ^ (2 ^ k)) ∨ (∃ p k : ℕ, p.Prime ∧ 3*n+2 = p ^ (2 ^ k))) →
    ((∃ p k : ℕ, p.Prime ∧ 4*n+1 = p ^ (2 ^ k)) ∨ (∃ p k : ℕ, p.Prime ∧ 4*n+3 = p ^ (2 ^ k))) →
    ∃ r : ℕ, 1 < r ∧ ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)) → ¬ (r*n < q ∧ q < r*(n+1))

/-- The other cases require three simultaneous primes, with the offsets determined by n. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 4, 5, 6, 9, 12, 14, 24, 56} : Finset ℕ) → n%3 ≠ 1 →
    (2*n+1).Prime → (if n%2=0 then 3*n+1 else 3*n+2).Prime →
    (if n%3=0 then 4*n+1 else 4*n+3).Prime →
    ∃ r : ℕ, 1 < r ∧ ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)) → ¬ (r*n < q ∧ q < r*(n+1))

theorem branches_of_parent (h : OMA.R_oeis_a228518_R1.H2) : H1 ∧ H2 := by
  have liftPrime (q : ℕ) (hp : q.Prime) : (∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)) := ⟨q,0,hp,by simp⟩
  constructor
  · intro a ha s n he hn hx hm h2 h3 h4
    exact h n hn hx h2 h3 h4
  · intro n hn hx hm p2 p3 p4
    apply h n hn hx (liftPrime _ p2)
    · split_ifs at p3
      · exact Or.inl (liftPrime _ p3)
      · exact Or.inr (liftPrime _ p3)
    · split_ifs at p4
      · exact Or.inl (liftPrime _ p4)
      · exact Or.inr (liftPrime _ p4)

theorem main : H1 → H2 → OMA.R_oeis_a228518_R1.H2 := by
  intro hs hp n hn hx h2 h3 h4
  have h1 : n ≠ 1 := by intro e; subst n; exact hx (by decide)
  have h4' : n ≠ 4 := by intro e; subst n; exact hx (by decide)
  by_cases hm : n%3=1
  · obtain ⟨k,hk⟩ := FermiDiracCases.forced_three_tower hm h2
    have hkl : 2≤k := by
      by_contra! e
      have casesk : k=0 ∨ k=1 := by omega
      rcases casesk with e|e <;> subst k <;> norm_num at hk <;> omega
    exact CubicOrbit.gap_orbit k n hkl hk
  · rcases FermiDiracCases.prime_pattern_or_square n (by omega) h2 h3 h4 with hsq|hprime
    · rcases hsq with ⟨s,he⟩ | ⟨s,he⟩ | ⟨s,he⟩
      · exact hs 2 (by decide) s n (by simpa only [pow_two] using he) hn hx hm h2 h3 h4
      · exact hs 3 (by decide) s n (by simpa only [pow_two] using he) hn hx hm h2 h3 h4
      · exact hs 4 (by decide) s n (by simpa only [pow_two] using he) hn hx hm h2 h3 h4
    · exact hp n hn hx hm hprime.1 hprime.2.1 hprime.2.2.2
end OMA.R_oeis_a228518_R1_H2_R1
