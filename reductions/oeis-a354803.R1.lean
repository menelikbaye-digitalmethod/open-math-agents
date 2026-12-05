import OMAStatements.S_oeis_a354803

/-!
Scott R. Shannon introduced the sequence and its adjacent products in 2022.
The products (A354804) exhaust all positive integers. In particular every prime
power occurs as a sequence term, and the term 1 recurs arbitrarily late.
https://oeis.org/A354803 and https://oeis.org/A354804
-/
-- Credit: @KoaOkano

namespace OMA.R_oeis_a354803_R1

open OMA.S_oeis_a354803

private noncomputable def x (t : ℕ) : ℕ := (terms t).headD 0
private noncomputable def edge (t : ℕ) : ℕ := x (t+1) * x t

private theorem x_zero : x 0 = 1 := rfl
private theorem x_succ (t : ℕ) : x (t+1) = next (terms t) := rfl

private theorem least_next (l : List ℕ) (h : 0 < l.headD 0) :
    IsLeast {m : ℕ | 0 < m ∧ m.Coprime (l.headD 0) ∧ m * l.headD 0 ∉ prods l} (next l) := by
  apply isLeast_csInf
  let B := ((prods l).toFinset).sum id
  obtain ⟨p,hpbig,hp⟩ := Nat.exists_infinite_primes (B+l.headD 0+1)
  refine ⟨p,hp.pos,hp.coprime_iff_not_dvd.2 (fun hd => ?_),fun hm => ?_⟩
  · have := Nat.le_of_dvd h hd
    omega
  · have hb : p*l.headD 0 ≤ B :=
      Finset.single_le_sum_of_canonicallyOrdered (f := id) (List.mem_toFinset.2 hm)
    have := Nat.le_mul_of_pos_right p h
    omega

private theorem pos (t : ℕ) : 0 < x t := by
  induction t with
  | zero => decide
  | succ t ih => exact (least_next (terms t) ih).1.1

private theorem step (t : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ m.Coprime (x t) ∧ m*x t ∉ prods (terms t)} (x (t+1)) :=
  least_next (terms t) (pos t)

private theorem history_succ (t : ℕ) :
    prods (terms (t+1)) = edge t :: prods (terms t) := by
  have hn : terms t ≠ [] := by
    intro h
    have q := pos t
    simp [x,h] at q
  change prods (next (terms t) :: terms t) = (next (terms t) * (terms t).headD 0) :: _
  cases h : terms t with
  | nil => contradiction
  | cons a rest => rfl

private theorem history (t y : ℕ) : y ∈ prods (terms t) ↔ ∃ i < t, edge i = y := by
  induction t with
  | zero => simp [terms,prods]
  | succ t ih =>
    rw [history_succ,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,hi,he⟩)
      · exact ⟨t,by omega,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inr ⟨i,h,he⟩
      · exact Or.inl he.symm

/-- No adjacent product is repeated. -/
private theorem edges_injective : Function.Injective edge := by
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((step j).1.2.2 ((history j _).2 ⟨i,lt,h⟩)).elim
  · exact eq
  · exact ((step i).1.2.2 ((history i _).2 ⟨j,gt,h.symm⟩)).elim

private theorem late_large_product (C : ℕ) : ∃ T, ∀ t, T < t → C < edge t := by
  have fin : (edge ⁻¹' Set.Iic C).Finite := (Set.finite_Iic C).preimage edges_injective.injOn
  obtain ⟨T,hT⟩ := fin.bddAbove
  exact ⟨T,fun t ht => by by_contra! he; exact ht.not_ge (hT (show t ∈ edge ⁻¹' Set.Iic C from he))⟩

private theorem unbounded_terms (c : ℕ) : ∃ t, c < x t := by
  by_contra! h
  obtain ⟨T,hT⟩ := late_large_product (c*c)
  exact (hT (T+1) (by omega)).not_ge (Nat.mul_le_mul (h _) (h _))

private theorem avoids_prime {p t : ℕ} (hp : p.Prime) (h : ∀ i ≤ t, ¬ p ∣ x i)
    {v : ℕ} (hv : v ∈ prods (terms t)) : ¬ p ∣ v := by
  obtain ⟨i,hi,rfl⟩ := (history t v).1 hv
  intro hd
  rcases hp.dvd_mul.1 hd with h1 | h2
  · exact h (i+1) (by omega) h1
  · exact h i (by omega) h2

private theorem first_prime {p : ℕ} (hp : p.Prime) :
    ∃ t, x (t+1) = p ∧ (x t = 1 ∨ x (t+2) = 1) := by
  have least : ∀ t, (∀ i ≤ t, ¬ p ∣ x i) → x (t+1) ≤ p := by
    intro t ht
    apply (step t).2
    exact ⟨hp.pos,hp.coprime_iff_not_dvd.2 (ht _ le_rfl),
      fun hm => avoids_prime hp ht hm (dvd_mul_right p _)⟩
  have ex : ∃ t, p ∣ x t := by
    by_contra! h
    obtain ⟨t,ht⟩ := unbounded_terms p
    cases t with
    | zero => rw [x_zero] at ht; have := hp.two_le; omega
    | succ t => exact ht.not_ge (least t (fun i _ => h i))
  have hs := Nat.find_spec ex
  have hprev : ∀ i < Nat.find ex, ¬ p ∣ x i := fun _ hi => Nat.find_min ex hi
  cases ht : Nat.find ex with
  | zero => rw [ht,x_zero] at hs; exact (hp.not_dvd_one hs).elim
  | succ t =>
    rw [ht] at hs hprev
    have prev : ∀ i ≤ t, ¬ p ∣ x i := fun i hi => hprev i (by omega)
    have eq := Nat.le_antisymm (least t prev) (Nat.le_of_dvd (pos _) hs)
    refine ⟨t,eq,?_⟩
    by_cases h1 : x t = 1
    · exact Or.inl h1
    right
    apply Nat.le_antisymm _ (pos _)
    apply (step _).2
    refine ⟨by decide,Nat.coprime_one_left _,?_⟩
    change 1 * x (t+1) ∉ prods (terms (t+1))
    rw [one_mul,eq,history_succ,List.mem_cons]
    rintro (he | he)
    · change p = x (t+1) * x t at he
      rw [eq] at he
      exact h1 (by nlinarith [hp.pos, pos t])
    · exact avoids_prime hp prev he (dvd_refl p)

/-- The vertex 1 occurs after every prescribed index. -/
private theorem one_often (N : ℕ) : ∃ t, N < t ∧ x t = 1 := by
  let B := (Finset.range (N+2)).sum x
  obtain ⟨p,hB,hp⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨t,eq,ht⟩ := first_prime hp
  have hlate : N < t := by
    by_contra! h
    have small : x (t+1) ≤ B := Finset.single_le_sum_of_canonicallyOrdered
      (f := x) (Finset.mem_range.mpr (by omega))
    omega
  rcases ht with ht | ht
  · exact ⟨t,hlate,ht⟩
  · exact ⟨t+2,by omega,ht⟩

/-- Every positive integer occurs as an adjacent product in A354804. -/
private theorem product_coverage {m : ℕ} (hm : 0 < m) : ∃ t, edge t = m := by
  by_contra! h
  obtain ⟨T,hT⟩ := late_large_product m
  obtain ⟨t,ht,hone⟩ := one_often T
  have hb : x (t+1) ≤ m := (step t).2 ⟨hm,by simp [hone],by
    rw [hone,mul_one,history]; rintro ⟨j,_,hj⟩; exact h j hj⟩
  exact (hT _ ht).not_ge (by simpa [edge,hone] using hb)

/-- A coprime factorization of a prime power has a unit factor. -/
private theorem power_factor {u v p k : ℕ} (hp : p.Prime) (hcop : u.Coprime v)
    (h : u*v = p^k) : u = p^k ∨ v = p^k := by
  have du : u ∣ p^k := h ▸ dvd_mul_right u v
  have dv : v ∣ p^k := h ▸ dvd_mul_left v u
  obtain ⟨a,_,hu⟩ := (Nat.dvd_prime_pow hp).1 du
  obtain ⟨b,_,hv⟩ := (Nat.dvd_prime_pow hp).1 dv
  by_cases ha : a = 0
  · subst a; simp at hu; simp [hu] at h; exact Or.inr h
  by_cases hb : b = 0
  · subst b; simp at hv; simp [hv] at h; exact Or.inl h
  have hpu : p ∣ u := hu ▸ dvd_pow_self _ ha
  have hpv : p ∣ v := hv ▸ dvd_pow_self _ hb
  exact (hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)).elim

theorem prime_powers_occur {p k : ℕ} (hp : p.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = p^k := by
  obtain ⟨t,ht⟩ := product_coverage (pow_pos hp.pos k)
  rcases power_factor hp (step t).1.2.1 ht with h | h
  · exact ⟨t+2,by omega, h⟩
  · exact ⟨t+1,by omega, h⟩

theorem one_recurrent (N : ℕ) : ∃ n, N < n ∧ a n = 1 := by
  obtain ⟨t,ht,he⟩ := one_often N
  exact ⟨t+1,by omega,he⟩

/-- The terms of the companion sequence A354804 give the positive integers exactly once. -/
theorem adjacent_products :
    Function.Injective (fun t : ℕ => a (t+2)*a (t+1)) ∧
    ∀ m : ℕ, 0 < m → ∃ t : ℕ, a (t+2)*a (t+1) = m :=
  ⟨edges_injective,fun _ hm => product_coverage hm⟩

/-- Coverage for integers with two distinct prime factors. -/
def H1 : Prop := ∀ m : ℕ, m.primeFactors.card = 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Coverage for integers with at least three distinct prime factors. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m.primeFactors.card → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354803.main := by
  intro h1 h2 m hm
  by_cases e : m = 1
  · exact ⟨1,by decide,by rw [e]; rfl⟩
  by_cases hp : IsPrimePow m
  · obtain ⟨p,k,hprime,_,rfl⟩ := (isPrimePow_nat_iff m).1 hp
    exact prime_powers_occur hprime
  have hc : 1 < m.primeFactors.card := Finset.one_lt_card_iff_nontrivial.2
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ m)).1 hp)
  by_cases h : m.primeFactors.card = 2
  · exact h1 _ h
  · exact h2 _ (by omega)

end OMA.R_oeis_a354803_R1
