import OMAStatements.S_oeis_a398603

namespace OMA.R_oeis_a398603_R1

open OMA.S_oeis_a398603

private theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  rw [Nat.pow_mod]
  interval_cases x % 4 <;> decide

private theorem p1_mod_four {k : ℕ} (h : P1 k) : k % 4 ≠ 3 := by
  obtain ⟨x, y, rfl⟩ := h
  rw [Nat.add_mod]
  rcases sq_mod_four x with h | h <;> rcases sq_mod_four y with g | g <;> simp [h, g]

private theorem halve_term {k : ℕ} (h : P1 (2*k)) : P1 k := by
  obtain ⟨x,y,hxy⟩ := h
  have parity (u : ℕ) : u^2 % 2 = u%2 := by
    have hu := Nat.mod_lt u (by decide : 0 < 2)
    rw [Nat.pow_mod]
    interval_cases u%2 <;> decide
  have ordered (a b : ℕ) (hab : b ≤ a) (hs : a^2+b^2=2*k) : P1 k := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    have g := congrArg (fun z : ℕ => z % 2) hs
    change ((b+c)^2+b^2)%2 = (2*k)%2 at g
    rw [Nat.add_mod, parity, parity] at g
    have hc : c = 2*(c/2) := by omega
    refine ⟨b+c/2, c/2, ?_⟩
    have hs' : (b+2*(c/2))^2+b^2=2*k := by simpa only [← hc] using hs
    nlinarith [hs']
  rcases le_total y x with hle | hle
  · exact ordered x y hle hxy
  · exact ordered y x hle (by simpa [Nat.add_comm] using hxy)

private theorem normal_residues {n m d : ℕ} (hn : 4 ≤ n) (hb : d*(n-1) ≤ m)
    (hp : ∀ i < n, P1 (m-d*i)) :
    d % 2 = 0 ∧ (m % 2 = 1 → d % 4 = 0) := by
  let a := m-d*3
  have hlen := (Nat.mul_le_mul_left d (show 3 ≤ n-1 by omega)).trans hb
  have forward (i : ℕ) (hi : i ≤ 3) : (a%4 + ((d%4)*(i%4))%4)%4 ≠ 3 := by
    have him := Nat.mul_le_mul_left d hi
    have eq : m-d*(3-i) = a+d*i := by dsimp [a]; rw [Nat.mul_sub]; omega
    have h := p1_mod_four (hp (3-i) (by omega))
    rw [eq, Nat.add_mod, Nat.mul_mod d i] at h
    exact h
  have table : ∀ a d : Fin 4,
      (∀ i : Fin 4, (a.val+(d.val*(i.val%4))%4)%4 ≠ 3) →
      d.val=0 ∨ (d.val=2 ∧ a.val%2=0) := by decide
  have g := table ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨d%4,Nat.mod_lt _ (by decide)⟩
    (fun i => forward i.val (by omega))
  change d%4=0 ∨ (d%4=2 ∧ (a%4)%2=0) at g
  dsimp [a] at g
  rcases g with e | ⟨e,f⟩ <;> omega

private theorem prime_not_square {p : ℕ} (hp : p.Prime) (b : ℕ) : b^2 ≠ p := by
  intro h
  have hd : b ∣ p := ⟨b, by simpa [pow_two] using h.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with e | e
  · subst b
    have one : p = 1 := by simpa using h.symm
    exact hp.ne_one one
  · subst b
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]

private theorem good_prime_square {p t : ℕ} (hp : p.Prime) (hr : p%4=1)
    (ht : t ≠ 0) (hd : p ∣ t) : P2 (t^2) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ordered (a b : ℕ) (hab : b ≤ a) (hs : a^2+b^2=p) : P2 (t^2) := by
    have hb : 0 < b := by
      by_contra! z
      have e : b=0 := by omega
      exact prime_not_square hp a (by simpa [e] using hs)
    have hne : b ≠ a := by
      rintro rfl
      omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨s,rfl⟩ := hd
    have hc : 0 < c := by omega
    have hpos : 0 < s := by contrapose! ht; simp [show s=0 by omega]
    refine ⟨s*((2*b+c)*c), s*(2*(b+c)*b), by positivity, by positivity, ?_⟩
    rw [← hs]
    ring
  rcases le_total y x with hle | hle
  · exact ordered x y hle h
  · exact ordered y x hle (by simpa [Nat.add_comm] using h)

/-- Check the finite range against positive-coordinate progressions. For each length a
single positive example supplies a finite cutoff on the endpoint that must be searched. -/
def H1 : Prop := ∀ n, 13 ≤ n → n ≤ 37 → ∀ m d : ℕ, 0 < d → d * (n - 1) ≤ m →
    (∀ i < n, P1 (m - d * i)) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

/-- For the remaining lengths only odd progressions of step divisible by four that
pass through a square with no prime factor 1 modulo 4 in its root require a competitor. -/
def H2 : Prop := ∀ n, 38 ≤ n → ∀ m d t : ℕ, 0 < d → 4 ∣ d → m % 2 = 1 →
    d * (n - 1) ≤ m → (∀ i < n, P1 (m - d * i)) →
    (∃ i < n, m - d * i = t ^ 2) → (∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ t) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398603.main := by
  classical
  intro finite tail n hn
  let S (P : ℕ → Prop) := {m : ℕ | ∃ d : ℕ, 0 < d ∧ d*(n-1) ≤ m ∧ ∀ i < n, P (m-d*i)}
  change sInf (S P1) = sInf (S P2)
  have incl : S P2 ⊆ S P1 := by
    rintro m ⟨d, hd, hb, hp⟩
    refine ⟨d, hd, hb, fun i hi => ?_⟩
    obtain ⟨x,y,_,_,h⟩ := hp i hi
    exact ⟨x,y,h⟩
  by_cases exists1 : (S P1).Nonempty
  · let m := sInf (S P1)
    obtain ⟨d, hd, hb, hp⟩ := Nat.sInf_mem exists1
    change d*(n-1) ≤ m at hb
    change ∀ i < n, P1 (m-d*i) at hp
    have least (u : ℕ) (hu : u ∈ S P1) : m ≤ u := Nat.sInf_le hu
    have residues := normal_residues (by omega : 4 ≤ n) hb hp
    have odd : m % 2 = 1 := by
      by_contra! he
      let b := m/2
      let e := d/2
      have mb : m = 2*b := by dsimp [b]; omega
      have de : d = 2*e := by dsimp [e]; omega
      have hepos : 0 < e := by omega
      have half_mem : b ∈ S P1 := by
        refine ⟨e, hepos, ?_, fun i hi => ?_⟩
        · rw [de, mb, Nat.mul_assoc] at hb
          omega
        · apply halve_term
          have hi' := hp i hi
          rwa [mb,de,Nat.mul_assoc,← Nat.mul_sub] at hi'
      have bad := least b half_mem
      have hlen := (Nat.mul_le_mul_left d (show 1 ≤ n-1 by omega)).trans hb
      simp only [Nat.mul_one] at hlen
      omega
    have four : 4 ∣ d := Nat.dvd_of_mod_eq_zero (residues.2 odd)
    have replace : ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D*(n-1) ≤ M ∧ ∀ i < n, P2 (M-D*i) := by
      by_cases small : n ≤ 37
      · exact finite n hn small m d hd hb hp
      · by_cases allpos : ∀ i < n, P2 (m-d*i)
        · exact ⟨m,d,le_rfl,hd,hb,allpos⟩
        · push_neg at allpos
          obtain ⟨i, hi, hbad⟩ := allpos
          obtain ⟨x,y,hxy⟩ := hp i hi
          have axis : ∃ t : ℕ, m-d*i = t^2 := by
            by_cases hx : x=0
            · exact ⟨y, by simpa [hx] using hxy.symm⟩
            · by_cases hy : y=0
              · exact ⟨x, by simpa [hy] using hxy.symm⟩
              · exact (hbad ⟨x,y,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy,hxy⟩).elim
          obtain ⟨t,ht⟩ := axis
          have tn : t ≠ 0 := by
            rintro rfl
            obtain ⟨e, he⟩ := four
            have bound := (Nat.mul_le_mul_left d (show i ≤ n-1 by omega)).trans hb
            rw [he, Nat.mul_assoc] at ht bound
            simp only [zero_pow (by decide : 2 ≠ 0)] at ht
            omega
          apply tail n (by omega) m d t hd four odd hb hp ⟨i,hi,ht⟩
          intro p hprime hr hdvd
          exact hbad (ht ▸ good_prime_square hprime hr tn hdvd)
    obtain ⟨M,D,hM,hD,hb',hp'⟩ := replace
    have mem : M ∈ S P2 := ⟨D,hD,hb',hp'⟩
    exact le_antisymm (least _ (incl (Nat.sInf_mem ⟨M,mem⟩))) ((Nat.sInf_le mem).trans hM)
  · have empty2 : ¬ (S P2).Nonempty := fun h => exists1 (h.mono incl)
    rw [Set.not_nonempty_iff_eq_empty.mp exists1, Set.not_nonempty_iff_eq_empty.mp empty2]

end OMA.R_oeis_a398603_R1
