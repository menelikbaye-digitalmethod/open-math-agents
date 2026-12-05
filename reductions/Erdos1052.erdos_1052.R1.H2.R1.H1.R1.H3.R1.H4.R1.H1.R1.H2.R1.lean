import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

/-!
A single external factor of five cannot balance any nonempty group of odd prime-power
components of size at least seven. Deleting the seed factor five therefore preserves
reachability of every odd prime from the remaining divisors of the binary seed. A path
to five either descends through simple sources throughout, or has a final repeated
source distinct from five followed by a descending simple path.

The unitary divisor product identity is due to Subbarao and Warren. The imported
formalization is by @adammcarter and the parent reduction is by @mattdorman.
Desk note #291044 by @classicluna proposed studying direct two-cycles at five.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1

open Finset

/-- A residual seed prime reaches five through simple, strictly decreasing sources. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 30 = 19 ∧ 19 ≤ q ∧ 5 ∣ 1 + q) →
    let O := n.primeFactors.erase 2
    let R := ((2 ^ padicValNat 2 n + 1) / 5).primeFactors
    let E := fun p q : ℕ => p ∈ O ∧ q ∈ O ∧ q ∣ 1 + p ^ n.factorization p
    let F := fun p q : ℕ => E p q ∧ n.factorization p = 1 ∧ 2 * q ≤ p + 1
    (∀ b ∈ O, ∃ r ∈ R, r ∈ O ∧ Relation.ReflTransGen E r b) →
    (∃ r ∈ R, r ≠ 5 ∧ r ∈ O ∧ Relation.ReflTransGen F r 5) → padicValNat 2 n ≤ A

/-- Every route from the residual seed to five uses a repeated source. A last such source precedes a simple descending suffix. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 30 = 19 ∧ 19 ≤ q ∧ 5 ∣ 1 + q) →
    let O := n.primeFactors.erase 2
    let R := ((2 ^ padicValNat 2 n + 1) / 5).primeFactors
    let E := fun p q : ℕ => p ∈ O ∧ q ∈ O ∧ q ∣ 1 + p ^ n.factorization p
    let F := fun p q : ℕ => E p q ∧ n.factorization p = 1 ∧ 2 * q ≤ p + 1
    (∀ b ∈ O, ∃ r ∈ R, r ∈ O ∧ Relation.ReflTransGen E r b) →
    ¬ (∃ r ∈ R, r ≠ 5 ∧ r ∈ O ∧ Relation.ReflTransGen F r 5) →
    (∃ r ∈ R, ∃ z ∈ S, ∃ y ∈ O, r ≠ 5 ∧ z ≠ 5 ∧ r ∈ O ∧
      Relation.ReflTransGen E r z ∧ E z y ∧ Relation.ReflTransGen F y 5) → padicValNat 2 n ≤ A

/-- The odd components of a nonempty set, all of size at least seven, cannot
meet their demand from their own successors and a single extra factor of five. -/
theorem five_cut {T : Finset ℕ} (x : ℕ → ℕ) (nonempty : T.Nonempty)
    (components : ∀ p ∈ T, 7 ≤ x p ∧ Odd (x p)) :
    ¬ (∏ p ∈ T, x p) ∣ 5 * ∏ p ∈ T, (1 + x p) := by
  let X := ∏ p ∈ T, x p
  let h := fun p => (1 + x p) / 2
  let V := ∏ p ∈ T, h p
  have evenRow (p : ℕ) (hp : p ∈ T) : 1 + x p = 2 * h p := by
    obtain ⟨u, hu⟩ := (components p hp).2
    dsimp [h]
    omega
  have rows : (∏ p ∈ T, (1 + x p)) = 2 ^ T.card * V := by
    calc _ = ∏ p ∈ T, (2 * h p) := prod_congr rfl evenRow
         _ = _ := by rw [prod_mul_distrib, prod_const]
  have cop : X.Coprime 2 := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (components p hp).2.not_two_dvd_nat).symm
  have Xpos : 0 < X := Finset.prod_pos (fun p hp => by have := (components p hp).1; omega)
  have Vpos : 0 < V := Finset.prod_pos (fun p hp => by have := evenRow p hp; omega)
  have lo : X ≤ 2 ^ T.card * V := by
    rw [← rows]
    exact prod_le_prod' fun p _ => Nat.le_add_left _ _
  have hi : 7 ^ T.card * V ≤ 4 ^ T.card * X := by
    have b := prod_le_prod' (s := T) (f := fun p => 7 * h p) (g := fun p => 4 * x p)
      (fun p hp => by have := (components p hp).1; have := evenRow p hp; omega)
    simpa only [prod_mul_distrib, prod_const] using b
  intro div
  have divided : X ∣ 2 ^ T.card * (5 * V) := by
    rw [rows] at div
    simpa only [Nat.mul_left_comm] using div
  obtain ⟨t, ht⟩ := (cop.pow_right T.card).dvd_of_dvd_mul_left divided
  have tp : 0 < t := by
    by_contra! tz
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have lower : 5 ≤ 2 ^ T.card * t := by
    apply Nat.le_of_mul_le_mul_left (c := X) _ Xpos
    calc X * 5 ≤ 5 * (2 ^ T.card * V) := by simpa only [Nat.mul_comm X 5] using Nat.mul_le_mul_left 5 lo
         _ = 2 ^ T.card * (5 * V) := by ring
         _ = X * (2 ^ T.card * t) := by rw [ht]; ring
  have upper : 7 ^ T.card * t ≤ 5 * 4 ^ T.card := by
    apply Nat.le_of_mul_le_mul_left (c := X) _ Xpos
    calc X * (7 ^ T.card * t) = 7 ^ T.card * (X * t) := by ring
         _ = 5 * (7 ^ T.card * V) := by rw [← ht]; ring
         _ ≤ 5 * (4 ^ T.card * X) := Nat.mul_le_mul_left 5 hi
         _ = X * (5 * 4 ^ T.card) := by ring
  have cardpos := Finset.card_pos.mpr nonempty
  by_cases small : T.card ≤ 2
  · have cases : T.card = 1 ∨ T.card = 2 := by omega
    rcases cases with one | two
    · rw [one] at lower upper
      norm_num at lower upper
      omega
    · rw [two] at lower upper
      norm_num at lower upper
      omega
  · have gap : 5 * 4 ^ T.card < 7 ^ T.card := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ T.card by omega)
      have cmp := Nat.pow_le_pow_left (by decide : 4 ≤ 7) k
      have positive := pow_pos (by decide : 0 < (4:ℕ)) k
      rw [hk, pow_add, pow_add]
      norm_num
      omega
    have step := Nat.mul_le_mul_left (7 ^ T.card) (show 1 ≤ t by omega)
    rw [Nat.mul_one] at step
    omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)

/-- Every odd prime is reachable from the residual binary seed. The path may
stop at its first visit to its target. A predecessor-closed set disjoint from
that seed would have only one external factor of five to pay its demand. -/
theorem residual_reaches {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬ 3 ∣ n)
    (fiveSq : 5 ^ 2 ∣ n) (seed : 1 + 2 ^ n.factorization 2 = 5 * B) :
    let O := n.primeFactors.erase 2
    let E := fun p q : ℕ => p ∈ O ∧ q ∈ O ∧ q ∣ 1 + p ^ n.factorization p
    ∀ b ∈ O, ∃ r ∈ B.primeFactors, r ∈ O ∧ Relation.ReflTransGen (fun p q => E p q ∧ p ≠ b) r b := by
  classical
  intro O E b hb
  let edge := fun p q => E p q ∧ p ≠ b
  let T := O.filter (fun p => Relation.ReflTransGen edge p b)
  let x := fun p : ℕ => p ^ n.factorization p
  let X := ∏ p ∈ T, x p
  let row := fun p => 1 + x p
  have bt : b ∈ T := mem_filter.mpr ⟨hb, Relation.ReflTransGen.refl⟩
  have inO : T ⊆ O := filter_subset _ _
  have inN : T ⊆ n.primeFactors := inO.trans (erase_subset ..)
  have component (p : ℕ) (pt : p ∈ T) : 7 ≤ x p ∧ Odd (x p) := by
    have pn := inN pt
    have prime := Nat.prime_of_mem_primeFactors pn
    have p2 := (mem_erase.mp (inO pt)).1
    have odd := prime.odd_of_ne_two p2
    refine ⟨?_, odd.pow⟩
    by_cases five : p = 5
    · subst p
      have e5 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hn.2.ne').mp fiveSq
      exact (by decide : 7 ≤ 5^2).trans (Nat.pow_le_pow_right (by decide) e5)
    · have p3 : p ≠ 3 := fun eq => no3 (eq ▸ Nat.dvd_of_mem_primeFactors pn)
      have oddMod := Nat.odd_iff.mp odd
      have low := prime.two_le
      have exponent := (prime.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors pn)
      exact (show 7 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  have cut := five_cut x ⟨b,bt⟩ component
  by_contra absent
  have bpos : 0 < B := Nat.pos_of_ne_zero fun z =>
    (by positivity : 0 < 1 + 2 ^ n.factorization 2).ne' (seed.trans (by rw [z, Nat.mul_zero]))
  have cleanSeed : X.Coprime B := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors (inN hr)
    apply Nat.Coprime.pow_left _ (rp.coprime_iff_not_dvd.mpr ?_)
    intro rd
    exact absent ⟨r, Nat.mem_primeFactors.mpr ⟨rp,rd,bpos.ne'⟩, (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  have outside : X.Coprime (∏ p ∈ O \ T, row p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨po, out⟩ := Finset.mem_sdiff.mp hp
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors (inN hr)
    apply Nat.Coprime.pow_left _ (rp.coprime_iff_not_dvd.mpr ?_)
    intro d
    apply out
    have pb : p ≠ b := fun he => out (he ▸ bt)
    have step : edge p r := ⟨⟨po, inO hr, d⟩, pb⟩
    exact mem_filter.mpr ⟨po, Relation.ReflTransGen.head step (mem_filter.mp hr).2⟩
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have demand : X ∣ n := by
    rw [← prod_primeFactors_pow_self hn.2.ne']
    exact prod_dvd_prod_of_subset _ _ x inN
  have allRows : (∏ p ∈ n.primeFactors, row p) = 2 * n := prod_eq_two_mul hn
  have oddRows := Finset.prod_erase_mul n.primeFactors row two
  have split := Finset.prod_sdiff (f := row) inO
  change (∏ p ∈ O, row p) * (1 + 2 ^ n.factorization 2) = ∏ p ∈ n.primeFactors, row p at oddRows
  rw [← split, seed, allRows] at oddRows
  have total : X ∣ (B * ∏ p ∈ O \ T, row p) * (5 * ∏ p ∈ T, row p) := by
    have perm : (B * ∏ p ∈ O \ T, row p) * (5 * ∏ p ∈ T, row p) = 2 * n := by
      rw [← oddRows]; ring
    rw [perm]
    exact demand.trans (dvd_mul_left n 2)
  exact cut ((cleanSeed.mul_right outside).dvd_of_dvd_mul_left total)

/-- Split a path at its last edge whose source fails the given condition. -/
theorem last_exception {E : ℕ → ℕ → Prop} (P : ℕ → Prop) {r b : ℕ}
    (path : Relation.ReflTransGen E r b) :
    Relation.ReflTransGen (fun p q => E p q ∧ P p) r b ∨
    ∃ u v, Relation.ReflTransGen E r u ∧ ¬ P u ∧ E u v ∧
      Relation.ReflTransGen (fun p q => E p q ∧ P p) v b := by
  classical
  induction path with
  | refl => exact Or.inl .refl
  | @tail u v before step ih =>
    by_cases good : P u
    · rcases ih with h | ⟨s,t,pre,bad,edge,post⟩
      · exact Or.inl (h.tail ⟨step,good⟩)
      · exact Or.inr ⟨s,t,pre,bad,edge,post.tail ⟨step,good⟩⟩
    · exact Or.inr ⟨u,v,before,good,step,.refl⟩

/-- Every simple odd source on a path pays at least twice the next prime. -/
theorem simple_step {n p q : ℕ} (hp : p ∈ n.primeFactors.erase 2)
    (hq : q ∈ n.primeFactors.erase 2) (source : q ∣ 1 + p ^ n.factorization p)
    (simple : n.factorization p = 1) : 2 * q ≤ p + 1 := by
  have hpodd := (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).odd_of_ne_two (mem_erase.mp hp).1
  have hqodd := (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).odd_of_ne_two (mem_erase.mp hq).1
  apply Nat.le_of_dvd (Nat.succ_pos p)
  apply (Nat.prime_two.coprime_iff_not_dvd.mpr hqodd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
  · exact even_iff_two_dvd.mp hpodd.add_one
  · simpa only [simple, pow_one, Nat.add_comm 1] using source

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, bound₁⟩ ⟨B, bound₂⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hs card inad no3 large simple3 even3 witness parity sources phase mod20 no25 five donor
  let O := n.primeFactors.erase 2
  let c := (2 ^ padicValNat 2 n + 1) / 5
  let R := c.primeFactors
  let E := fun p q : ℕ => p ∈ O ∧ q ∈ O ∧ q ∣ 1 + p ^ n.factorization p
  let F := fun p q : ℕ => E p q ∧ n.factorization p = 1 ∧ 2 * q ≤ p + 1
  have seedFive := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one phase
  have seedEq : 1 + 2 ^ n.factorization 2 = 5 * c := by
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1]
    exact (Nat.mul_div_cancel' seedFive).symm
  have no5 : 5 ∉ R := by
    intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors h
    apply no25
    refine ⟨k, ?_⟩
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at seedEq
    rw [seedEq, hk]
    ring
  have square := ((hs 5).mp five).2.2
  have fiveO : 5 ∈ O := mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
    ⟨by decide, (by decide : 5 ∣ 5^2).trans square, hn.2.ne'⟩⟩
  have paths := residual_reaches hn no3 square seedEq
  have cover : ∀ b ∈ O, ∃ r ∈ R, r ∈ O ∧ Relation.ReflTransGen E r b := by
    intro b hb
    obtain ⟨r, hr, ro, reach⟩ := paths b hb
    exact ⟨r, hr, ro, Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ reach⟩
  by_cases plain : ∃ r ∈ R, r ≠ 5 ∧ r ∈ O ∧ Relation.ReflTransGen F r 5
  · exact (bound₁ n hn S hs card inad no3 large simple3 even3 witness parity sources phase mod20 no25 five donor
      cover plain).trans (le_max_left _ _)
  · obtain ⟨r, hr, ro, route⟩ := paths 5 fiveO
    have r5 : r ≠ 5 := fun eq => no5 (eq ▸ hr)
    let G := fun p q : ℕ => E p q ∧ p ≠ 5
    change Relation.ReflTransGen G r 5 at route
    have descend (x y : ℕ) (h : Relation.ReflTransGen (fun p q => G p q ∧ n.factorization p = 1) x y) :
        Relation.ReflTransGen F x y := by
      apply Relation.ReflTransGen.mono _ x y h
      intro p q step
      exact ⟨step.1.1, step.2, simple_step step.1.1.1 step.1.1.2.1 step.1.1.2.2 step.2⟩
    rcases last_exception (fun p => n.factorization p = 1) route with direct | ⟨z,y,pre,notSimple,zy,post⟩
    · exact (plain ⟨r,hr,r5,ro,descend _ _ direct⟩).elim
    · have zo : z ∈ O := zy.1.1
      have prime := Nat.prime_of_mem_primeFactors (mem_erase.mp zo).2
      have nz := (prime.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors (mem_erase.mp zo).2)
      have zS : z ∈ S := (hs z).mpr ⟨prime, (mem_erase.mp zo).1,
        (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      have pathToZ : Relation.ReflTransGen E r z := Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ pre
      exact (bound₂ n hn S hs card inad no3 large simple3 even3 witness parity sources phase mod20 no25 five donor
        cover plain ⟨r,hr,z,zS,y,zy.1.2.1,r5,zy.2,ro,pathToZ,zy.1,descend _ _ post⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
