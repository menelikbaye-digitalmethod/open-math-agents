import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

/-!
The shift of 1291 forces 17 and 19, and the shift of 19 forces 5.
After the forced chain 547, 137, 23 is cancelled, the shifts of these
four primes spend three of the five powers of 3. The remaining primes
are enumerated in increasing order between two exact abundancy bounds.

The forced shifts follow @drdedge’s parent. The path estimates and
cancellation adapt @alanaut24, @gregplumbly, @aroth01, @adammcarter
and @ryansolves. The finite search extends @hkvst’s ordered checker
to a set of initially known primes that need not form an initial interval.
-/
namespace ThreeSeven1291

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 256 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 6 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 6 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 6 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 6 == 0 then 3
  else if (3 ^ 5 * succProd X) % 3 ^ 6 == 0 then 4 else 5

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 256 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))



/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 256 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx



theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)



theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 256 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 256 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 256 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith



/-- The first unlisted prime is built from unused factors of the prefix. -/
theorem least_factors {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N p : ℕ}
    (h : St P X Y N) (hp : p ∈ P) (hpX : p ∉ X)
    (least : ∀ q ∈ P, q < p → q ∈ X) :
    ∃ i j d : ℕ, 1 ≤ i ∧ j < 6 ∧ d ∈ subProds (opens X) ∧
      (3^j * succProd X) % 3^6 ≠ 0 ∧ p + 1 = 2^i * (3^j * d) := by
  obtain ⟨hXP, hXn, _, _⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := least c hcP (by have := hc.two_le; omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  refine ⟨i, j, d, hi1, hjL, hmem, ?_, hpw⟩
  intro h0
  have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
  have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
    (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
  rw [Finset.prod_singleton] at h4
  exact C.led ((Nat.dvd_of_mod_eq_zero h0).trans (h3.trans h4))

/-- A successful tail bound supplies a least remaining prime below the cutoff. -/
theorem least_remaining {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N U : ℕ}
    (h : St P X Y N) (hU : lowOk X U = true) :
    ∃ p ∈ P, p ∉ X ∧ N ≤ p ∧ p < U ∧ (∀ q ∈ P, q < p → q ∈ X) ∧
      St P (p :: X) Y (p + 1) := by
  classical
  let T := P.filter (fun q => q ∉ X)
  have he : ∃ q ∈ T, q < U := by
    by_contra! hno
    apply low_kill C (X := X) (Y := Y) (N := U) (hchk := hU)
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro q hq hlt
    by_contra hx
    exact (not_le_of_gt hlt) (hno q (Finset.mem_filter.mpr ⟨hq,hx⟩))
  obtain ⟨z, hz, hzU⟩ := he
  let p := T.min' ⟨z,hz⟩
  have hpin : p ∈ T := T.min'_mem _
  obtain ⟨hpP,hpX⟩ := Finset.mem_filter.mp hpin
  have hleast : ∀ q ∈ P, q < p → q ∈ X := by
    intro q hq hlt
    by_contra hx
    exact hlt.not_ge (T.min'_le q (Finset.mem_filter.mpr ⟨hq,hx⟩))
  have hN : N ≤ p := by
    by_contra! hlt
    exact hpX (h.2.2.2 p hpP hlt)
  refine ⟨p,hpP,hpX,hN,(T.min'_le z hz).trans_lt hzU,hleast,?_⟩
  have hi := incl h hpP hpX
  refine ⟨hi.1,hi.2.1,hi.2.2.1,?_⟩
  intro q hq hlt
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl | rfl
  · exact List.mem_cons_of_mem _ (hleast q hq hl)
  · exact List.mem_cons_self

/-- A prime whose individual weight exceeds the remaining margin is impossible. -/
theorem least_margin {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N p : ℕ}
    (h : St P X Y N) (hp : p ∈ P) (hpX : p ∉ X) :
    256 * succProd X / (2 * 243 * X.prod - 256 * succProd X) < p := by
  have hu : ¬ 2 * 243 * X.prod ≤ 256 * succProd X := fun le =>
    up_kill C h (decide_eq_true le)
  have hdpos : 0 < 2 * 243 * X.prod - 256 * succProd X := by omega
  have hq : ¬ 2 * 243 * (p :: X).prod ≤ 256 * succProd (p :: X) := fun le =>
    up_kill C (incl h hp hpX) (decide_eq_true le)
  simp only [List.prod_cons, succProd, List.map_cons] at hq
  apply (Nat.div_lt_iff_lt_mul hdpos).mpr
  rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
  unfold succProd
  nlinarith

/-- Test the permitted powers of two multiplying a fixed odd part. -/
def levels (test : ℕ → Bool) (U : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, b => if U < b then true else test (b-1) && levels test U k (2*b)

theorem levels_sound {test : ℕ → Bool} {U : ℕ} : ∀ k b t : ℕ,
    levels test U k b = true → t < k → 2^t*b ≤ U → test (2^t*b-1) = true
  | 0, b, t, _, ht, _ => by omega
  | k+1, b, t, h, ht, hU => by
    have hb : b ≤ U := le_trans (Nat.le_mul_of_pos_left b (by positivity : 0 < 2^t)) hU
    simp only [levels, if_neg (not_lt.mpr hb), Bool.and_eq_true] at h
    cases t with
    | zero => simpa using h.1
    | succ t =>
      have eqn : 2^(t+1)*b = 2^t*(2*b) := by ring
      rw [eqn] at hU ⊢
      exact levels_sound k (2*b) t h.2 (by omega) hU

def fromExp (L w : ℕ) := Nat.log2 (L / w) + 1

theorem fromExp_le {L w i : ℕ} (hw : 0 < w) (hi : 1 ≤ i) (h : L < 2^i*w) :
    fromExp L w ≤ i := by
  by_cases hzero : L / w = 0
  · simp [fromExp, hzero, hi]
  · have ht := Nat.log2_self_le hzero
    have hu : L / w < 2 ^ i := (Nat.div_lt_iff_lt_mul hw).mpr h
    have hh : Nat.log2 (L / w) < i := by
      by_contra! hbad
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      omega
    unfold fromExp
    omega

/-- The cutoff is a proposed integer. Its tail inequality is checked at every node. -/
def cutoff (A B e : ℕ) :=
  4 + ((2*e+4)*2^128*A) / (A*2^128 - B*(2^128+1))

/-- Try a divisor product for this bucket. A full gcd needs a finer bucket. -/
def gcdStep (p D : ℕ) (next : Unit → Bool) : Bool :=
  let g := Nat.gcd D p
  if g ≤ 1 then false else if g < p then true else next ()

theorem gcdStep_prime {p : ℕ} (hp : p.Prime) {D : ℕ} {next : Unit → Bool}
    (hn : next () = false) : gcdStep p D next = false := by
  rcases (Nat.dvd_prime hp).1 (Nat.gcd_dvd_right D p) with he | he
  · simp [gcdStep, he]
  · simp [gcdStep, he, hn]

/-- Enumerate squarefree divisors whose doubled value fits below the cutoff. -/
def parts (test : ℕ → Bool) (U : ℕ) : List ℕ → ℕ → Bool
  | [], d => test d
  | c :: cs, d =>
    parts test U cs d &&
      (decide (U < 2*(c*d)) || parts test U cs (c*d))

def left3 (S : ℕ) : ℕ :=
  if (3*S)%729==0 then 0 else if (9*S)%729==0 then 1 else if (27*S)%729==0 then 2
  else if (81*S)%729==0 then 3 else if (243*S)%729==0 then 4 else 5

def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) &&
    decide ((2^128+1)*B*(U+1)^(E+1) < 2^128*A*(U-1)^E*(U-3))

theorem parts_sound {test : ℕ → Bool} {U : ℕ} : ∀ (O : List ℕ) (start d : ℕ),
    (∀ c ∈ O, 0 < c) → d ∈ subProds O → 2*(start*d) ≤ U →
    parts test U O start = true → test (start*d) = true
  | [], start, d, _, hd, _, ht => by
    obtain rfl : d = 1 := by simpa [subProds] using hd
    simpa [parts] using ht
  | c::cs, start, d, hp, hd, hU, htest => by
    have ht : ∀ q ∈ cs, 0 < q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    simp only [parts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htest
    simp only [subProds, List.mem_append, List.mem_map] at hd
    obtain h0 | ⟨e,he,rfl⟩ := hd
    · exact parts_sound cs start d ht h0 hU htest.1
    · have ep : 0 < e := by
        have aux : ∀ (l : List ℕ), (∀ q ∈ l, 0 < q) → ∀ r ∈ subProds l, 0 < r := by
          intro l h
          induction l with
          | nil => simp [subProds]
          | cons x xs ih =>
            intro r hr
            simp only [subProds, List.mem_append, List.mem_map] at hr
            rcases hr with hr | ⟨t, ht, rfl⟩
            · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) r hr
            · exact Nat.mul_pos (h x List.mem_cons_self)
                (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) t ht)
        exact aux cs ht e he
      have hbound : 2*(c*start)*e ≤ U := by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hU
      have hh := htest.2.resolve_left (not_lt.mpr ((Nat.le_mul_of_pos_right _ ep).trans hbound))
      have hr := parts_sound cs (c*start) e ht he (by simpa only [Nat.mul_assoc] using hbound) hh
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hr

theorem open_insert {X : List ℕ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : ∀ x ∈ X, ¬ p ∣ x+1) :
    opens (p::X) = p :: (opens X).filter (fun c => (p+1)%c != 0) := by
  have hp1 := hp.two_le
  have hself : (p+1)%p ≠ 0 := by
    rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hall : X.all (fun x => (x+1)%p != 0) = true := by
    apply List.all_eq_true.mpr
    intro x h
    exact bne_iff_ne.mpr (fun hmod => hx x h (Nat.dvd_of_mod_eq_zero hmod))
  unfold opens
  simp only [List.all_cons, List.filter_cons, bne_iff_ne.mpr hself, hall,
    Bool.true_and, if_true, List.filter_filter]

theorem left3_eq (X : List ℕ) : left3 (succProd X) = ledgerLeft X := by
  rfl

theorem exponent_fits {X : List ℕ} {j : ℕ} (hj : j < 6)
    (hmod : (3^j * succProd X) % 3^6 ≠ 0) : j ≤ left3 (succProd X) := by
  rw [left3_eq]
  unfold ledgerLeft
  split_ifs with h1 h2 h3 h4 h5
  · by_contra! hlt
    exact hmod (Nat.mod_eq_zero_of_dvd (pow_mul_dvd (by omega : 1 ≤ j)
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))))
  · by_contra! hlt
    exact hmod (Nat.mod_eq_zero_of_dvd (pow_mul_dvd (by omega : 2 ≤ j)
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))))
  · by_contra! hlt
    exact hmod (Nat.mod_eq_zero_of_dvd (pow_mul_dvd (by omega : 3 ≤ j)
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))))
  · by_contra! hlt
    exact hmod (Nat.mod_eq_zero_of_dvd (pow_mul_dvd (by omega : 4 ≤ j)
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))))
  · by_contra! hlt
    exact hmod (Nat.mod_eq_zero_of_dvd (pow_mul_dvd (by omega : 5 ≤ j)
      (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))))
  · omega

/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^128+1) < A*2^128) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^128
  let b := B*(2^128+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^128*A = (2*e+4)*(A*2^128) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

/-- The entries correspond in order to the doubles of b. Zero marks a possible
prime and every positive entry is checked as a proper divisor. -/
def rowCheck (cap : ℕ) (hits : List ℕ) : List ℕ → ℕ → Bool
  | [], b => decide (cap < b)
  | f :: fs, b =>
    let p := b-1
    (if f=0 then decide (p ∈ hits) else decide (1<f ∧ f<p ∧ p%f=0)) &&
      rowCheck cap hits fs (2*b)

theorem rowCheck_sound {cap : ℕ} {hits : List ℕ} : ∀ (fs : List ℕ) (b t : ℕ),
    rowCheck cap hits fs b = true → 2^t*b ≤ cap → (2^t*b-1).Prime → 2^t*b-1 ∈ hits
  | [], b, t, h, hcap, _ => by
    have hb : b ≤ 2^t*b := Nat.le_mul_of_pos_left b (by positivity)
    simp only [rowCheck, decide_eq_true_eq] at h
    omega
  | f::fs, b, t, h, hcap, hp => by
    simp only [rowCheck, Bool.and_eq_true] at h
    cases t with
    | zero =>
      simp only [pow_zero,one_mul] at hp ⊢
      by_cases hf : f=0
      · simpa [hf] using h.1
      · have hd : 1<f ∧ f<b-1 ∧ (b-1)%f=0 := by simpa [hf] using h.1
        obtain hor := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd.2.2)
        omega
    | succ k =>
      have hz : 2^(k+1)*b = 2^k*(2*b) := by ring
      rw [hz] at hcap hp ⊢
      exact rowCheck_sound fs (2*b) k h.2 hcap hp

structure Row where
  w : ℕ
  cap : ℕ
  hits : List ℕ
  sorted : hits.Pairwise (· ≤ ·)
  covers : ∀ i, 1 ≤ i → 2^i*w ≤ cap → (2^i*w-1).Prime → 2^i*w-1 ∈ hits

def makeRow (w cap : ℕ) (hits factors : List ℕ) (hs : hits.Pairwise (· ≤ ·))
    (hv : rowCheck cap hits factors (2*w) = true) : Row where
  w := w
  cap := cap
  hits := hits
  sorted := hs
  covers i hi hc hp := by
    have he : 2^(i-1)*(2*w) = 2^i*w := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hi]
    rw [← he] at hc hp ⊢
    exact rowCheck_sound factors (2*w) (i-1) hv hc hp

def runHits (test : ℕ → Bool) (L U : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps =>
    if U ≤ p then true else
      (decide (p < L) || test p) && runHits test L U ps

theorem runHits_sound {test : ℕ → Bool} {L U p : ℕ} (hl : L ≤ p) (hu : p < U) :
    ∀ ps, List.Pairwise (· ≤ ·) ps → p ∈ ps → runHits test L U ps = true → test p = true
  | [], _, h, _ => by simp at h
  | q::qs, ho, hm, hh => by
    obtain ⟨hq,hqs⟩ := List.pairwise_cons.mp ho
    have hqu : ¬ U ≤ q := by
      rcases List.mem_cons.mp hm with rfl | h
      · omega
      · have := hq p h
        omega
    simp only [runHits, if_neg hqu, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
    rcases List.mem_cons.mp hm with rfl | h
    · exact hh.1.resolve_left (by omega)
    · exact runHits_sound hl hu qs hqs h hh.2

def byRow (pool : ℕ → Row) (comp test : ℕ → Bool) (L U w : ℕ) : Bool :=
  let r := pool w
  if r.w == w && decide (U ≤ r.cap) then runHits test L U r.hits
  else
    let k := fromExp L w
    levels (fun p => comp p || test p) U (U.log2+1-k) (2^k*w)

theorem byRow_sound {pool : ℕ → Row} {comp test : ℕ → Bool}
    {L U w p i : ℕ} (hc : comp p = false) (hp : p.Prime)
    (hw : p + 1 = 2^i*w) (hw0 : 0 < w) (hi : 1 ≤ i) (hl : L ≤ p) (hu : p < U)
    (h : byRow pool comp test L U w = true) : test p = true := by
  unfold byRow at h
  dsimp only at h
  split at h
  next e =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
    obtain ⟨heq,hcap⟩ := e
    have hx := (pool w).covers i hi
    rw [heq, ← hw, Nat.add_sub_cancel] at hx
    exact runHits_sound hl hu _ (pool w).sorted (hx (by omega) hp) h
  next =>
    have hstart : fromExp L w ≤ i := fromExp_le hw0 hi (by omega)
    have hiU : i ≤ U.log2 := by
      apply (Nat.le_log2 (by omega : U ≠ 0)).mpr
      have := Nat.le_mul_of_pos_right (2^i) hw0
      omega
    let a := fromExp L w
    have eqn : 2^(i-a)*(2^a*w) = p+1 := by
      rw [← mul_assoc, ← pow_add,Nat.sub_add_cancel hstart]; exact hw.symm
    have hfinal := levels_sound (U := U) (U.log2+1-a) (2^a*w) (i-a) h
      (by dsimp [a]; omega) (by rw [eqn]; omega)
    simpa only [eqn,Nat.add_sub_cancel,hc,Bool.false_or] using hfinal

def banned := [3,23,137,547,10663]
def pins := [1291,19,17,5]

/-- Divisors of earlier shifts have already been recorded, including the large forced primes. -/
def Recorded (P : Finset ℕ) (X : List ℕ) : Prop :=
  (∀ f ∈ pins, f ∈ X) ∧ ∀ x ∈ X, ∀ q ∈ P, q ∣ x+1 → q ∈ X

/-- A cut may be reused only at the same bound, products and list of open primes. -/
def Dead (N Pi S : ℕ) (O : List ℕ) : Prop :=
  ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m → ∀ X : List ℕ,
    St P X banned N → Recorded P X →
    X.prod = Pi → succProd X = S → opens X = O → False

structure Closed where
  N : ℕ
  Pi : ℕ
  S : ℕ
  O : List ℕ
  sound : Dead N Pi S O

def reuse (cuts : List Closed) (N Pi S : ℕ) (O : List ℕ) : Bool :=
  cuts.any (fun c => N == c.N && Pi == c.Pi && S == c.S && O == c.O)

theorem reuse_sound {cuts : List Closed} {N Pi S : ℕ} {O : List ℕ}
    (h : reuse cuts N Pi S O = true) : Dead N Pi S O := by
  simp only [reuse, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨c, _, ⟨⟨hn,hp⟩,hs⟩,ho⟩ := h
  rw [hn,hp,hs,ho]
  exact c.sound

def audit (pool : ℕ → Row) (comp : ℕ → Bool) (cuts : List Closed) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, N, Pi, S, O =>
    if reuse cuts N Pi S O then true else
    let A := 2*243*Pi
    let B := 256*S
    if A ≤ B then true else
    let jleft := left3 S
    let E := O.length + jleft
    let U := cutoff A B E
    let L := max N (B / (A-B) + 1)
    decide (B*(2^128+1)<A*2^128) &&
      (decide (U ≤ L) || parts (fun d => (List.range (jleft+1)).all (fun j =>
        let w := 3^j*d
        byRow pool comp (fun p => decide (p ∈ banned ++ pins) ||
          audit pool comp cuts fuel (p+1) (p*Pi) ((p+1)*S) (p :: O.filter (fun c => (p+1)%c != 0)))
          L U w)) U O 1)

theorem audit_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (pool : ℕ → Row) (cuts : List Closed)
    (comp : ℕ → Bool) (hc : ∀ p : ℕ, p.Prime → comp p = false) :
    ∀ k X N, audit pool comp cuts k N X.prod (succProd X) (opens X) = true →
      St P X banned N → Recorded P X → False
  | 0, _, _, h, _, _ => by simp [audit] at h
  | k+1, X, N, h, hs, hxN => by
    let A := 2*243*X.prod
    let B := 256*succProd X
    let E := (opens X).length + left3 (succProd X)
    let U := cutoff A B E
    let L := max N (B / (A-B) + 1)
    by_cases hr : reuse cuts N X.prod (succProd X) (opens X) = true
    · exact reuse_sound hr C X hs hxN rfl rfl rfl
    by_cases hu : A ≤ B
    · exact up_kill C hs (decide_eq_true hu)
    change ¬ 2*243*X.prod ≤ 256*succProd X at hu
    simp only [audit, if_neg hr, if_neg hu, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hlow : lowOk X U = true := by
      have hnum := cutoff_valid A B E h.1
      simpa only [lowOk, tailCheck, U, A, B, E, left3_eq, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using hnum
    obtain ⟨p, hp, hpx, hn, hpu, hleast, hnext⟩ := least_remaining C hs hlow
    obtain ⟨i,j,d,hi,hj,hd,hmod,hw⟩ := least_factors C hs hp hpx hleast
    have hL : L ≤ p := max_le hn (least_margin C hs hp hpx)
    have hUL : ¬ U ≤ L := by omega
    let w := 3^j*d
    have hw0 : 0 < w := by
      by_contra! h0
      have hwz : 3^j*d = 0 := Nat.eq_zero_of_le_zero h0
      rw [hwz,mul_zero] at hw
      omega
    have h2d : 2*(1*d) ≤ U := by
      have ha : 2 ≤ 2^i := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi
      have hb : d ≤ 3^j*d := Nat.le_mul_of_pos_left _ (by positivity)
      have he := Nat.mul_le_mul ha hb
      simp only [one_mul]; omega
    have ha := h.2.resolve_left hUL
    have hcheck := parts_sound (opens X) 1 d
      (fun c hmem => (C.hP c (hs.1 c (List.mem_filter.mp hmem).1)).1.pos) hd h2d ha
    simp only [one_mul, List.all_eq_true] at hcheck
    have hh := hcheck j (List.mem_range.mpr (Nat.lt_succ_of_le (exponent_fits hj hmod)))
    have hfinal := byRow_sound (U := U) (L := L) (w := w)
      (hc p (C.hP p hp).1) (C.hP p hp).1 hw hw0 hi hL hpu hh
    have hpy : p ∉ banned ++ pins := by
      intro hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hs.2.2.1 p hy hp
      · exact hpx (hxN.1 p hy)
    simp only [decide_eq_false hpy, Bool.false_or] at hfinal
    have hopen := open_insert (C.hP p hp).1 (C.hP p hp).2
      (X := X) (fun x hx hd => hpx (hxN.2 x hx p hp hd))
    apply audit_sound C pool cuts comp hc k (p::X) (p+1) _ hnext
    · refine ⟨fun f hf => List.mem_cons_of_mem _ (hxN.1 f hf), ?_⟩
      intro x hx q hq hd
      rcases List.mem_cons.mp hx with eq | hx
      · subst x
        have hb := two_mul_le (C.hP q hq).1 (C.hP q hq).2 (C.hP p hp).1 (C.hP p hp).2 hd
        have ht := (C.hP q hq).1.two_le
        exact List.mem_cons_of_mem _ (hleast q hq (by omega))
      · exact List.mem_cons_of_mem _ (hxN.2 x hx q hq hd)
    · simpa only [List.prod_cons, succProd, List.map_cons, hopen] using hfinal

def certifyState (pool : ℕ → Row) (comp : ℕ → Bool) (hc : ∀ p : ℕ, p.Prime → comp p = false)
    (cuts : List Closed) (N Pi S : ℕ) (O : List ℕ)
    (h : audit pool comp cuts 48 N Pi S O = true) : Closed :=
  ⟨N,Pi,S,O,by
    intro m P C X hs hxN hPi hS hO
    rw [← hPi, ← hS, ← hO] at h
    exact audit_sound C pool cuts comp hc 48 X N h hs hxN⟩



private def row1 : Row := makeRow 1 36028797018963967 [1, 3, 7, 31, 127, 8191, 131071, 524287, 2147483647] [0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3] (by decide +kernel) (by decide +kernel)
private def row127 : Row := makeRow 127 34909494181887 [4261412863] [11, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 113, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17] (by decide +kernel) (by decide +kernel)
private def row1291 : Row := makeRow 1291 693100347391 [165247, 169213951] [29, 3, 23, 3, 109, 3, 0, 3, 19, 3, 41, 3, 149, 3, 53, 3, 0, 3, 3613, 3, 83, 3, 89, 3, 23, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row165247 : Row := makeRow 165247 11355687372193791 [84606463] [167, 3, 5, 3, 499, 3, 5, 3, 0, 3, 5, 3, 37, 3, 5, 3, 239, 3, 5, 3, 227, 3, 5, 3, 71, 3, 5, 3, 61, 3, 5, 3, 181, 3, 5] (by decide +kernel) (by decide +kernel)
private def row63463 : Row := makeRow 63463 136285754753023 [] [5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 373, 3, 5, 3, 7, 3, 5, 3, 59, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row131071 : Row := makeRow 131071 137437904895 [4194271, 67108351, 68718952447] [11, 3, 13, 3, 0, 3, 71, 3, 0, 3, 11, 3, 8941, 3, 13, 3, 61, 3, 0] (by decide +kernel) (by decide +kernel)
private def row524287 : Row := makeRow 524287 4398038122495 [1048573, 16777183] [0, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 59, 3, 5, 3, 20897, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row11 : Row := makeRow 11 3096224743817215 [43, 738197503] [3, 0, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 229, 3, 5, 3, 743, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 43, 3, 5, 3, 7, 3, 5, 3, 269, 3, 5, 3, 19, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row823 : Row := makeRow 823 14139032338431 [1685503] [5, 3, 29, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 643, 3, 5, 3, 7, 3, 5, 3, 113, 3, 5, 3, 23, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1048573 : Row := makeRow 1048573 8796067856383 [2147477503] [5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1685503 : Row := makeRow 1685503 57913442098479103 [] [5, 3, 7, 3, 5, 3, 101, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 31, 3, 5, 3, 43, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row524221 : Row := makeRow 524221 35179875794943 [274842779647] [17, 3, 41, 3, 1447, 3, 29, 3, 17, 3, 43, 3, 37, 3, 73, 3, 17, 3, 0, 3, 2372141, 3, 41, 3, 17] (by decide +kernel) (by decide +kernel)
private def row262111 : Row := makeRow 262111 2251516345843711 [524221, 549686607871, 562879086460927] [0, 3, 13, 3, 137, 3, 761, 3, 41, 3, 5197, 3, 71, 3, 13, 3, 131, 3, 28627, 3, 0, 3, 61, 3, 23, 3, 13, 3, 41, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row8191 : Row := makeRow 8191 4397509640191 [16381, 262111, 1048447] [0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 1531, 3, 11, 3, 7, 3, 19, 3, 33601, 3, 7, 3, 11, 3, 23, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row4194271 : Row := makeRow 4194271 36028513551122431 [33554167, 137437872127] [7, 3, 0, 3, 229, 3, 7, 3, 31, 3, 43, 3, 7, 3, 0, 3, 19, 3, 7, 3, 20333, 3, 31013, 3, 7, 3, 3229, 3, 31, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row104521 : Row := makeRow 104521 219196424191 [214059007] [7, 3, 71, 3, 11, 3, 7, 3, 61, 3, 0, 3, 7, 3, 11, 3, 19, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row1397 : Row := makeRow 1397 187502166015 [5722111, 366215167] [3, 37, 3, 7, 3, 29, 3, 43, 3, 7, 3, 0, 3, 31, 3, 7, 3, 0, 3, 101, 3, 7, 3, 31, 3, 186041] (by decide +kernel) (by decide +kernel)
private def row7933 : Row := makeRow 7933 68143951118335 [63463, 1015423] [5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 67, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 2801, 3, 5, 3, 41, 3] (by decide +kernel) (by decide +kernel)
private def row163957 : Row := makeRow 163957 171921375231 [5246623] [17, 3, 5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 167, 3, 5, 3, 17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row16777183 : Row := makeRow 16777183 140737211531263 [] [5, 3, 19, 3, 5, 3, 17, 3, 5, 3, 33773, 3, 5, 3, 17, 3, 5, 3, 47, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row13183 : Row := makeRow 13183 13823377407 [] [5, 3, 263, 3, 5, 3, 29, 3, 5, 3, 7, 3, 5, 3, 71, 3, 5, 3, 25097] (by decide +kernel) (by decide +kernel)
private def row698093 : Row := makeRow 698093 366001782783 [] [3, 139, 3, 7, 3, 29, 3, 31, 3, 7, 3, 83, 3, 419, 3, 7, 3, 31] (by decide +kernel) (by decide +kernel)
private def row97927 : Row := makeRow 97927 13458984396652543 [50138623, 205367803903, 841186524790783] [7, 3, 5, 3, 13, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1048447 : Row := makeRow 1048447 549688180735 [2096893, 8588877823, 137422045183] [0, 3, 5, 3, 29, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row8059801 : Row := makeRow 8059801 528207118335 [] [41, 3, 7, 3, 167, 3, 1993, 3, 7, 3, 317, 3, 45853, 3, 7] (by decide +kernel) (by decide +kernel)
private def row144847 : Row := makeRow 144847 303766175743 [74161663, 1186586623] [19, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 151, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row14201 : Row := makeRow 14201 14890827775 [908863, 232669183] [3, 43, 3, 5, 3, 0, 3, 5, 3, 331, 3, 5, 3, 0, 3, 5, 3, 353567, 3] (by decide +kernel) (by decide +kernel)
private def row2096893 : Row := makeRow 2096893 549687918591 [] [5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 21407, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row9053 : Row := makeRow 9053 303768272895 [144847] [3, 7, 3, 0, 3, 29, 3, 7, 3, 19, 3, 59, 3, 7, 3, 61, 3, 73, 3, 7, 3, 1327, 3, 1531] (by decide +kernel) (by decide +kernel)
private def row783421 : Row := makeRow 783421 26287246671871 [6267367, 410738229247] [29, 3, 0, 3, 7, 3, 1777, 3, 2269, 3, 7, 3, 19, 3, 4909, 3, 7, 3, 0, 3, 199, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row2147483647 : Row := makeRow 2147483647 4503599625273343 [] [9241, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 19, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row12241 : Row := makeRow 12241 205369901055 [24481, 97927, 391711, 1566847, 100278271, 1604452351, 6417809407] [0, 3, 0, 3, 0, 3, 0, 3, 13, 3, 1307, 3, 0, 3, 47, 3, 0, 3, 0, 3, 13, 3, 29] (by decide +kernel) (by decide +kernel)
private def row16381 : Row := makeRow 16381 8588361727 [33548287] [181, 3, 7, 3, 19, 3, 233, 3, 7, 3, 0, 3, 1381, 3, 7, 3, 7247, 3] (by decide +kernel) (by decide +kernel)
private def row67108351 : Row := makeRow 67108351 549751611391 [536866807] [31, 3, 0, 3, 7, 3, 761, 3, 11, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row62983 : Row := makeRow 62983 264169848831 [] [5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 53, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row84606463 : Row := makeRow 84606463 11089538318335 [] [5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 19, 3, 5, 3, 53, 3] (by decide +kernel) (by decide +kernel)
private def row33554167 : Row := makeRow 33554167 35184094216191 [1073733343] [17, 3, 5, 3, 0, 3, 5, 3, 17, 3, 5, 3, 79, 3, 5, 3, 17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1015423 : Row := makeRow 1015423 2180604288303103 [8123383] [5, 3, 0, 3, 5, 3, 13, 3, 5, 3, 281, 3, 5, 3, 69383, 3, 5, 3, 11, 3, 5, 3, 103, 3, 5, 3, 6197, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row391711 : Row := makeRow 391711 802224127 [783421] [0, 3, 577, 3, 113, 3, 53, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row6007 : Row := makeRow 6007 1574699007 [49209343] [41, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 53] (by decide +kernel) (by decide +kernel)
private def row1817717 : Row := makeRow 1817717 1951758767095807 [7445368831, 119125901311, 487939691773951] [3, 1151, 3, 19, 3, 53, 3, 43, 3, 31, 3, 0, 3, 41, 3, 0, 3, 4973, 3, 23, 3, 19, 3, 103, 3, 83, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row908863 : Row := makeRow 908863 1906023858175 [7270903, 1861351423] [5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row1007491 : Row := makeRow 1007491 33805788250111 [128958847, 2112861765631] [97, 3, 151, 3, 7, 3, 0, 3, 41, 3, 7, 3, 269, 3, 229, 3, 7, 3, 37, 3, 0, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row191 : Row := makeRow 191 6408896511 [] [3, 7, 3, 5, 3, 17, 3, 5, 3, 131, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row13 : Row := makeRow 13 223338299391 [103, 1663, 109051903] [5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 79, 3, 5, 3, 23, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 229, 3, 5, 3, 19, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1441781 : Row := makeRow 1441781 47244279807 [] [3, 61, 3, 5, 3, 683, 3, 5, 3, 457, 3, 5, 3, 23] (by decide +kernel) (by decide +kernel)
private def row1566847 : Row := makeRow 1566847 205369769983 [] [79, 3, 5, 3, 7, 3, 5, 3, 71, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row20986369 : Row := makeRow 20986369 44011605721087 [171920334847, 687681339391] [73, 3, 1523, 3, 587, 3, 11, 3, 29, 3, 19, 3, 0, 3, 0, 3, 11, 3, 73, 3] (by decide +kernel) (by decide +kernel)
private def row52230049 : Row := makeRow 52230049 13691793965055 [106967140351] [7, 3, 1663, 3, 739, 3, 7, 3, 19, 3, 0, 3, 7, 3, 21569, 3, 37] (by decide +kernel) (by decide +kernel)
private def row1040257 : Row := makeRow 1040257 2130446335 [] [71, 3, 5, 3, 887, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row7873 : Row := makeRow 7873 16510877695 [62983, 16123903] [5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 17, 3, 5, 3, 283, 3] (by decide +kernel) (by decide +kernel)
private def row90101 : Row := makeRow 90101 738107391 [5766463] [3, 383, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1062493 : Row := makeRow 1062493 34815770623 [135999103] [5, 3, 601, 3, 5, 3, 0, 3, 5, 3, 191161, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row6267367 : Row := makeRow 6267367 6571810619391 [200555743] [449, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 1987, 3, 5] (by decide +kernel) (by decide +kernel)
private def row3967 : Row := makeRow 3967 33277607935 [7933, 126943, 2031103, 519962623] [0, 3, 5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 353, 3] (by decide +kernel) (by decide +kernel)
private def row169213951 : Row := makeRow 169213951 88716843941887 [86637542911, 346550171647] [7, 3, 421, 3, 839, 3, 7, 3, 0, 3, 0, 3, 7, 3, 19, 3, 101, 3] (by decide +kernel) (by decide +kernel)
private def row1149731 : Row := makeRow 1149731 150697541631 [] [3, 7, 3, 5, 3, 17, 3, 5, 3, 149, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row87263 : Row := makeRow 87263 732015099903 [349051, 1396207, 22339327, 1429716991, 5718867967, 91501887487] [3, 0, 3, 0, 3, 7, 3, 0, 3, 43, 3, 7, 3, 0, 3, 0, 3, 7, 3, 0, 3, 23] (by decide +kernel) (by decide +kernel)
private def row8123383 : Row := makeRow 8123383 8517984452607 [] [5, 3, 53, 3, 5, 3, 79, 3, 5, 3, 7, 3, 5, 3, 23, 3, 5, 3, 29] (by decide +kernel) (by decide +kernel)
private def row126943 : Row := makeRow 126943 1039917055 [16248703, 259979263] [5, 3, 211, 3, 5, 3, 0, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row4261412863 : Row := makeRow 4261412863 35747322033864703 [] [5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row751 : Row := makeRow 751 201595027455 [6007, 6152191, 1574961151] [19, 3, 0, 3, 7, 3, 97, 3, 29, 3, 7, 3, 0, 3, 89, 3, 7, 3, 19, 3, 0, 3, 7, 3, 59, 3, 79559] (by decide +kernel) (by decide +kernel)
private def row16646017 : Row := makeRow 16646017 34091042815 [33292033, 8522760703] [0, 3, 5, 3, 13, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row349051 : Row := makeRow 349051 44678527 [] [499, 3, 23, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row15583 : Row := makeRow 15583 4183029710847 [1994623] [5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 139, 3, 5, 3, 7, 3, 5, 3, 89, 3, 5, 3, 11, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row4567 : Row := makeRow 4567 4903778910207 [9133, 37412863] [0, 3, 5, 3, 59, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 2671, 3, 5, 3, 193751, 3, 5, 3, 283, 3, 5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row5246623 : Row := makeRow 5246623 10745083903 [] [5, 3, 13, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row103 : Row := makeRow 103 108003327 [823, 13183, 210943, 54001663] [5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 19, 3, 5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row18540533 : Row := makeRow 18540533 2488468215169023 [311058526896127] [3, 271, 3, 7, 3, 1327, 3, 39953, 3, 7, 3, 5153, 3, 23, 3, 7, 3, 347, 3, 59, 3, 7, 3, 0, 3, 6167407] (by decide +kernel) (by decide +kernel)
private def row5722111 : Row := makeRow 5722111 46875533311 [2929720831] [4157, 3, 13, 3, 11, 3, 37, 3, 0, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row1073733343 : Row := makeRow 1073733343 140736376733695 [35184094183423] [5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row1554607 : Row := makeRow 1554607 101882724351 [3109213] [0, 3, 5, 3, 11, 3, 5, 3, 311, 3, 5, 3, 17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row31 : Row := makeRow 31 1015807 [61, 991, 3967, 63487, 253951] [0, 3, 13, 3, 0, 3, 0, 3, 59, 3, 0, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row67231 : Row := makeRow 67231 8812101631 [537847, 8605567, 550756351] [43, 3, 0, 3, 11, 3, 0, 3, 13, 3, 67, 3, 0, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row1077197 : Row := makeRow 1077197 2313262943174655 [17235151, 70595182591, 289157867896831] [3, 7, 3, 0, 3, 19, 3, 7, 3, 13, 3, 43, 3, 7, 3, 0, 3, 41, 3, 7, 3, 13, 3, 19, 3, 7, 3, 0, 3, 839] (by decide +kernel) (by decide +kernel)
private def row16831 : Row := makeRow 16831 2206072831 [] [41, 3, 29, 3, 23, 3, 809, 3, 523, 3, 463, 3, 1303, 3, 313, 3] (by decide +kernel) (by decide +kernel)
private def row1803527 : Row := makeRow 1803527 1846811647 [] [3, 59, 3, 67, 3, 907, 3, 43, 3] (by decide +kernel) (by decide +kernel)
private def row33288097 : Row := makeRow 33288097 272696090623 [] [61, 3, 5, 3, 13, 3, 5, 3, 251, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row134651 : Row := makeRow 134651 282383613951 [137882623, 35297951743] [3, 13, 3, 5, 3, 23, 3, 5, 3, 0, 3, 5, 3, 13, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2147477503 : Row := makeRow 2147477503 18014346961485823 [70368542818303] [5, 3, 29, 3, 5, 3, 1511, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 1381, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row33292033 : Row := makeRow 33292033 8522760447 [] [5, 3, 17, 3, 5, 3, 23] (by decide +kernel) (by decide +kernel)
private def row2883221 : Row := makeRow 2883221 1547917487767551 [] [3, 479, 3, 5, 3, 17, 3, 5, 3, 19, 3, 5, 3, 17, 3, 5, 3, 31, 3, 5, 3, 17, 3, 5, 3, 47, 3, 5] (by decide +kernel) (by decide +kernel)
private def row383 : Row := makeRow 383 12851347455 [1531, 98047, 1568767, 25100287] [3, 0, 3, 11, 3, 127, 3, 0, 3, 173, 3, 0, 3, 11, 3, 0, 3, 131, 3, 127, 3, 29, 3, 11] (by decide +kernel) (by decide +kernel)
private def row81930733 : Row := makeRow 81930733 335588282367 [10487133823] [5, 3, 17, 3, 5, 3, 0, 3, 5, 3, 17] (by decide +kernel) (by decide +kernel)
private def row66576067 : Row := makeRow 66576067 8726258253823 [2130434143] [19, 3, 5, 3, 0, 3, 5, 3, 31, 3, 5, 3, 181, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1663 : Row := makeRow 1663 1743781887 [3405823, 54493183] [5, 3, 53, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row536866807 : Row := makeRow 536866807 70368206127103 [] [29, 3, 5, 3, 59, 3, 5, 3, 7, 3, 5, 3, 3299, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2101 : Row := makeRow 2101 275382271 [4201, 67231, 268927, 4302847, 17211391] [0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row214058881 : Row := makeRow 214058881 438392588287 [27399536767] [43, 3, 7, 3, 563, 3, 0, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row5766431 : Row := makeRow 5766431 755817644031 [23065723, 94477205503] [3, 0, 3, 5, 3, 23, 3, 5, 3, 29, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row5767157 : Row := makeRow 5767157 755912802303 [1476392191] [3, 149, 3, 7, 3, 19, 3, 0, 3, 7, 3, 61, 3, 4217, 3, 7] (by decide +kernel) (by decide +kernel)
private def row50138623 : Row := makeRow 50138623 1642942398463 [] [5, 3, 11, 3, 5, 3, 163, 3, 5, 3, 13, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row78091 : Row := makeRow 78091 1279442943 [624727, 9995647, 159930367] [47, 3, 0, 3, 317, 3, 0, 3, 11, 3, 0, 3, 23] (by decide +kernel) (by decide +kernel)
private def row66077 : Row := makeRow 66077 270651391 [] [3, 113, 3, 7, 3, 31, 3, 1871, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row100278271 : Row := makeRow 100278271 105149388292095 [51342474751, 52574694146047] [331, 3, 191, 3, 7, 3, 74713, 3, 0, 3, 7, 3, 67, 3, 349, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row143 : Row := makeRow 143 149946367 [571, 2287, 9151, 36607, 585727, 37486591] [3, 0, 3, 0, 3, 0, 3, 0, 3, 127, 3, 0, 3, 157, 3, 3617, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row12436729 : Row := makeRow 12436729 407526735871 [] [7, 3, 199, 3, 2423, 3, 7, 3, 577, 3, 29, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row66584449 : Row := makeRow 66584449 272729903103 [] [109, 3, 7, 3, 61, 3, 11, 3, 7, 3, 23] (by decide +kernel) (by decide +kernel)
private def row11534303 : Row := makeRow 11534303 94489010175 [46137211] [3, 0, 3, 7, 3, 19, 3, 307, 3, 7, 3, 13] (by decide +kernel) (by decide +kernel)
private def row7270903 : Row := makeRow 7270903 238252949503 [] [5, 3, 1303, 3, 5, 3, 31, 3, 5, 3, 137, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row47 : Row := makeRow 47 24641535 [751, 770047] [3, 11, 3, 0, 3, 31, 3, 53, 3, 17, 3, 11, 3, 0, 3, 31, 3, 17] (by decide +kernel) (by decide +kernel)
private def row145013 : Row := makeRow 145013 296986623 [2320207] [3, 19, 3, 0, 3, 7, 3, 41, 3, 29] (by decide +kernel) (by decide +kernel)
private def row537847 : Row := makeRow 537847 1101510655 [1075693] [0, 3, 5, 3, 7, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row18395569 : Row := makeRow 18395569 301393002495 [147164551, 588658207, 2354632831, 9418531327, 150696501247] [15439, 3, 0, 3, 0, 3, 0, 3, 0, 3, 37, 3, 0] (by decide +kernel) (by decide +kernel)
private def row3109213 : Row := makeRow 3109213 50941345791 [] [5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1075693 : Row := makeRow 1075693 17624154111 [8605543, 137688703, 2203019263] [5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row74161663 : Row := makeRow 74161663 155528279883775 [] [5, 3, 23, 3, 5, 3, 2677, 3, 5, 3, 7, 3, 5, 3, 19, 3, 5, 3, 41, 3] (by decide +kernel) (by decide +kernel)
private def row43 : Row := makeRow 43 2885681151 [5503] [5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 83, 3, 5, 3, 7, 3, 5, 3, 41, 3, 5, 3, 139, 3, 5] (by decide +kernel) (by decide +kernel)
private def row487 : Row := makeRow 487 63832063 [15583] [7, 3, 5, 3, 0, 3, 5, 3, 23, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row10074343 : Row := makeRow 10074343 330116071423 [] [5, 3, 83, 3, 5, 3, 13, 3, 5, 3, 37, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row6741193 : Row := makeRow 6741193 13805963263 [] [5, 3, 19, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row135998281 : Row := makeRow 135998281 557048958975 [] [83, 3, 17, 3, 2281, 3, 277, 3, 29, 3, 17] (by decide +kernel) (by decide +kernel)
private def row537853 : Row := makeRow 537853 4406091775 [] [5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 127, 3] (by decide +kernel) (by decide +kernel)
private def row825019 : Row := makeRow 825019 216273780735 [] [17, 3, 89, 3, 1123, 3, 11, 3, 17, 3, 31, 3, 29, 3, 1217, 3, 11] (by decide +kernel) (by decide +kernel)
private def row268927 : Row := makeRow 268927 68845311 [537853] [0, 3, 5, 3, 11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row5766463 : Row := makeRow 5766463 5904858111 [] [5, 3, 1867, 3, 5, 3, 12757, 3, 5] (by decide +kernel) (by decide +kernel)
private def row624727 : Row := makeRow 624727 5117763583 [] [37, 3, 5, 3, 2617, 3, 5, 3, 421, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row133168771 : Row := makeRow 133168771 272729643007 [] [131, 3, 7, 3, 11, 3, 17, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row1186586623 : Row := makeRow 1186586623 303766175487 [9492692983] [5, 3, 0, 3, 5, 3, 17] (by decide +kernel) (by decide +kernel)
private def row210943 : Row := makeRow 210943 1728045055 [] [5, 3, 11, 3, 5, 3, 157, 3, 5, 3, 47, 3] (by decide +kernel) (by decide +kernel)
private def row146407 : Row := makeRow 146407 307037732863 [] [23, 3, 5, 3, 7, 3, 5, 3, 3361, 3, 5, 3, 241, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2287 : Row := makeRow 2287 38369492991 [] [17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 2617, 3, 5, 3, 17, 3, 5, 3, 83, 3, 5] (by decide +kernel) (by decide +kernel)
private def row6121 : Row := makeRow 6121 1566975 [12241, 783487] [0, 3, 23, 3, 13, 3, 0] (by decide +kernel) (by decide +kernel)
private def row1994623 : Row := makeRow 1994623 522878451711 [255311743, 4084987903] [5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row246581 : Row := makeRow 246581 2019991551 [] [3, 13, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1674241 : Row := makeRow 1674241 13715382271 [3348481, 13393927] [0, 3, 0, 3, 7, 3, 11, 3, 19, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row263 : Row := makeRow 263 8824815615 [1051, 16831] [3, 0, 3, 7, 3, 0, 3, 13, 3, 7, 3, 109, 3, 19, 3, 7, 3, 67, 3, 13, 3, 7, 3, 59] (by decide +kernel) (by decide +kernel)
private def row8605567 : Row := makeRow 8605567 4406050303 [275378143] [4663, 3, 5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row991 : Row := makeRow 991 507391 [7927] [7, 3, 0, 3, 19, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row23065723 : Row := makeRow 23065723 5904825087 [] [5, 3, 13, 3, 5, 3, 1321] (by decide +kernel) (by decide +kernel)
private def row46137211 : Row := makeRow 46137211 1476390751 [92274421] [0, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row692813 : Row := makeRow 692813 11351048191 [11085007, 44340031] [3, 7, 3, 0, 3, 0, 3, 7, 3, 13, 3, 1723, 3] (by decide +kernel) (by decide +kernel)
private def row16783 : Row := makeRow 16783 549945343 [134263] [5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 29, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row200555743 : Row := makeRow 200555743 205369080831 [1604445943] [5, 3, 0, 3, 5, 3, 348731, 3, 5] (by decide +kernel) (by decide +kernel)
private def row61 : Row := makeRow 61 31231 [487, 1951] [11, 3, 0, 3, 0, 3, 37, 3] (by decide +kernel) (by decide +kernel)
private def row2031103 : Row := makeRow 2031103 8319397887 [16248823] [5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 79] (by decide +kernel) (by decide +kernel)
private def row738197503 : Row := makeRow 738197503 188978560767 [] [5, 3, 7, 3, 5, 3, 53] (by decide +kernel) (by decide +kernel)
private def row4158645193 : Row := makeRow 4158645193 34067621421055 [] [5, 3, 29, 3, 5, 3, 19, 3, 5, 3, 847129, 3] (by decide +kernel) (by decide +kernel)
private def row18301 : Row := makeRow 18301 74960895 [146407] [17, 3, 0, 3, 271, 3, 11, 3, 17, 3, 379] (by decide +kernel) (by decide +kernel)
private def row2137537 : Row := makeRow 2137537 2188837887 [] [11, 3, 5, 3, 17, 3, 5, 3, 19] (by decide +kernel) (by decide +kernel)
private def row99494467 : Row := makeRow 99494467 6520469389311 [] [11, 3, 5, 3, 7, 3, 5, 3, 193, 3, 5, 3, 13, 3, 5] (by decide +kernel) (by decide +kernel)
private def row3 : Row := makeRow 3 393215 [5, 11, 23, 47, 191, 383, 6143] [0, 0, 0, 0, 5, 0, 0, 13, 5, 37, 0, 11, 5, 23, 197, 421] (by decide +kernel) (by decide +kernel)
private def row10574581 : Row := makeRow 10574581 86626967551 [1353546367] [11, 3, 4621, 3, 571, 3, 0, 3, 1213, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row37412863 : Row := makeRow 37412863 38310771711 [4788846463] [5, 3, 2333, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row11532917 : Row := makeRow 11532917 377910624255 [46131667] [3, 0, 3, 7, 3, 101, 3, 29, 3, 7, 3, 193, 3, 67979] (by decide +kernel) (by decide +kernel)
private def row134263 : Row := makeRow 134263 2199764991 [] [5, 3, 83, 3, 5, 3, 11, 3, 5, 3, 3821, 3, 5] (by decide +kernel) (by decide +kernel)
private def row63487 : Row := makeRow 63487 2031583 [] [7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2517953 : Row := makeRow 2517953 5156767743 [10071811] [3, 0, 3, 7, 3, 53, 3, 61, 3, 7] (by decide +kernel) (by decide +kernel)
private def row88657811 : Row := makeRow 88657811 181571196927 [354631243] [3, 0, 3, 5, 3, 19, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row214059007 : Row := makeRow 214059007 109598211583 [] [19, 3, 5, 3, 2383, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row184549013 : Row := makeRow 184549013 377956378623 [738196051] [3, 0, 3, 41, 3, 13, 3, 167, 3, 4229] (by decide +kernel) (by decide +kernel)
private def row3348481 : Row := makeRow 3348481 13715378175 [1714422271] [31, 3, 23, 3, 17, 3, 13, 3, 0, 3, 31] (by decide +kernel) (by decide +kernel)
private def row862871881 : Row := makeRow 862871881 441790403071 [] [7, 3, 5779, 3, 17, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row9151 : Row := makeRow 9151 9595518975 [18301] [0, 3, 19, 3, 7, 3, 59, 3, 337, 3, 7, 3, 113, 3, 11, 3, 7, 3, 12583] (by decide +kernel) (by decide +kernel)
private def row1133 : Row := makeRow 1133 2320383 [18127, 290047] [3, 23, 3, 0, 3, 59, 3, 0, 3, 2039] (by decide +kernel) (by decide +kernel)
private def row1396207 : Row := makeRow 1396207 714857983 [] [13, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row7069456353313 : Row := makeRow 7069456353313 57912986446340095 [] [5, 3, 31, 3, 5, 3, 7, 3, 5, 3, 197, 3] (by decide +kernel) (by decide +kernel)
private def row571 : Row := makeRow 571 9355263 [4567, 292351] [7, 3, 0, 3, 11, 3, 7, 3, 0, 3, 47, 3, 7] (by decide +kernel) (by decide +kernel)
private def row585727 : Row := makeRow 585727 599784447 [] [17, 3, 5, 3, 7, 3, 5, 3, 17] (by decide +kernel) (by decide +kernel)
private def row92274421 : Row := makeRow 92274421 11811125887 [] [317, 3, 7, 3, 5059, 3] (by decide +kernel) (by decide +kernel)
private def row46136981 : Row := makeRow 46136981 3096200383299583 [] [3, 7, 3, 5, 3, 40993, 3, 5, 3, 71, 3, 5, 3, 7, 3, 5, 3, 23, 3, 5, 3, 73, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row107871433 : Row := makeRow 107871433 13807543423 [] [5, 3, 3257, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row494453 : Row := makeRow 494453 8101117951 [] [3, 11, 3, 577, 3, 7, 3, 101, 3, 67, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row49209343 : Row := makeRow 49209343 403122937855 [] [5, 3, 7, 3, 5, 3, 607, 3, 5, 3, 137, 3] (by decide +kernel) (by decide +kernel)
private def row776850583 : Row := makeRow 776850583 198873749247 [] [5, 3, 43, 3, 5, 3, 17] (by decide +kernel) (by decide +kernel)
private def row4201 : Row := makeRow 4201 1101266943 [34414591] [31, 3, 7, 3, 11, 3, 17, 3, 7, 3, 13, 3, 0, 3, 7, 3, 19] (by decide +kernel) (by decide +kernel)
private def row7927 : Row := makeRow 7927 253663 [] [83, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row676769311 : Row := makeRow 676769311 86626471807 [] [229, 3, 7, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row1604445943 : Row := makeRow 1604445943 102684540351 [] [5, 3, 41, 3, 5] (by decide +kernel) (by decide +kernel)
private def row776854891 : Row := makeRow 776854891 198874852095 [99437426047] [13, 3, 7, 3, 11, 3, 0] (by decide +kernel) (by decide +kernel)
private def row133152769 : Row := makeRow 133152769 136348435455 [4260888607] [41, 3, 7, 3, 0, 3, 331, 3, 7] (by decide +kernel) (by decide +kernel)
private def row184526581 : Row := makeRow 184526581 755820875775 [377910437887] [79, 3, 7, 3, 463, 3, 11, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row1951 : Row := makeRow 1951 499455 [15607, 249727] [47, 3, 0, 3, 149, 3, 0] (by decide +kernel) (by decide +kernel)
private def row24481 : Row := makeRow 24481 783391 [] [11, 3, 151, 3] (by decide +kernel) (by decide +kernel)
private def row6528859 : Row := makeRow 6528859 417846975 [] [17, 3, 7, 3, 19] (by decide +kernel) (by decide +kernel)
private def row98047 : Row := makeRow 98047 6425608191 [] [157, 3, 5, 3, 17, 3, 5, 3, 53, 3, 5, 3, 17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row3061 : Row := makeRow 3061 97951 [6121] [0, 3, 47, 3] (by decide +kernel) (by decide +kernel)
private def row17019253 : Row := makeRow 17019253 17427715071 [2178464383] [5, 3, 179, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2130702241 : Row := makeRow 2130702241 34909425516543 [] [3931, 3, 13, 3, 43, 3, 11, 3, 353, 3, 42643, 3, 521] (by decide +kernel) (by decide +kernel)
private def row52321 : Row := makeRow 52321 3348543 [1674271] [269, 3, 89, 3, 0] (by decide +kernel) (by decide +kernel)
private def row8605543 : Row := makeRow 8605543 1101509503 [] [5, 3, 157, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1604452351 : Row := makeRow 1604452351 1642959207423 [] [89, 3, 11, 3, 263, 3, 121421, 3, 13] (by decide +kernel) (by decide +kernel)
private def row341 : Row := makeRow 341 349183 [] [3, 29, 3, 5, 3, 139, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row693090699937 : Row := makeRow 693090699937 11355598027767807 [1386181399873] [0, 3, 5, 3, 15731, 3, 5, 3, 34721, 3, 5, 3, 11443] (by decide +kernel) (by decide +kernel)
private def row13807621609 : Row := makeRow 13807621609 14139004527615 [441843891487] [188311, 3, 193, 3, 0, 3, 19, 3, 317] (by decide +kernel) (by decide +kernel)
private def row1749161 : Row := makeRow 1749161 7164563455 [6996643] [3, 0, 3, 5, 3, 7, 3, 5, 3, 683, 3] (by decide +kernel) (by decide +kernel)
private def row1051 : Row := makeRow 1051 34439167 [8609791] [11, 3, 7, 3, 13, 3, 23, 3, 7, 3, 11, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row266305411 : Row := makeRow 266305411 34087092607 [532610821] [0, 3, 7, 3, 2267, 3] (by decide +kernel) (by decide +kernel)
private def row5895997 : Row := makeRow 5895997 96600014847 [] [5197, 3, 5, 3, 7, 3, 5, 3, 2399, 3, 5, 3, 20717] (by decide +kernel) (by decide +kernel)
private def row10071811 : Row := makeRow 10071811 165016551423 [20143621, 1289191807] [0, 3, 7, 3, 17, 3, 0, 3, 7, 3, 6397, 3, 17] (by decide +kernel) (by decide +kernel)
private def row16248823 : Row := makeRow 16248823 16638794751 [] [5, 3, 37, 3, 5, 3, 11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row15607 : Row := makeRow 15607 8182562815 [499423] [7, 3, 5, 3, 0, 3, 5, 3, 59, 3, 5, 3, 7, 3, 5, 3, 89, 3] (by decide +kernel) (by decide +kernel)
private def row180191 : Row := makeRow 180191 11532223 [720763] [3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row20117653 : Row := makeRow 20117653 1318430507007 [160941223, 2575059583] [5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 23] (by decide +kernel) (by decide +kernel)
private def row1568767 : Row := makeRow 1568767 401604351 [50200543] [7, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row147164551 : Row := makeRow 147164551 150696500223 [] [11, 3, 24611, 3, 7, 3, 461, 3, 269] (by decide +kernel) (by decide +kernel)
private def row4308821 : Row := makeRow 4308821 1103058175 [] [3, 13, 3, 5, 3, 269, 3] (by decide +kernel) (by decide +kernel)
private def row431433883 : Row := makeRow 431433883 883576592383 [] [5, 3, 719, 3, 5, 3, 40699, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row9133 : Row := makeRow 9133 18704383 [73063, 1169023] [5, 3, 0, 3, 5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row8522758417 : Row := makeRow 8522758417 1090913077375 [] [41, 3, 5, 3, 23, 3] (by decide +kernel) (by decide +kernel)
private def row1353707743 : Row := makeRow 1353707743 173274591103 [] [5, 3, 139, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row43637 : Row := makeRow 43637 2792767 [] [3, 23, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row24257 : Row := makeRow 24257 6209791 [388111] [3, 7, 3, 0, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row2130434143 : Row := makeRow 2130434143 34905032998911 [] [5, 3, 193, 3, 5, 3, 13, 3, 5, 3, 107, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1310904451 : Row := makeRow 1310904451 42955717050367 [] [17, 3, 97, 3, 11, 3, 23, 3, 17, 3, 107, 3, 10427, 3] (by decide +kernel) (by decide +kernel)
private def row532610821 : Row := makeRow 532610821 136348370175 [17043546271] [11, 3, 7, 3, 0, 3, 53] (by decide +kernel) (by decide +kernel)
private def row2320207 : Row := makeRow 2320207 9503567871 [] [131, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row4159168771 : Row := makeRow 4159168771 1064747205375 [33273350167, 532373602687] [17, 3, 0, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row859001 : Row := makeRow 859001 109952127 [3436003] [3, 0, 3, 5, 3, 19] (by decide +kernel) (by decide +kernel)
private def row930671093 : Row := makeRow 930671093 953007199231 [] [3, 7, 3, 23, 3, 67, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row969541 : Row := makeRow 969541 127079677951 [124101247, 496404991, 7942479871] [31, 3, 491, 3, 47, 3, 0, 3, 0, 3, 31, 3, 0, 3, 191, 3] (by decide +kernel) (by decide +kernel)
private def row46131667 : Row := makeRow 46131667 94477654015 [] [149, 3, 5, 3, 11, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row92263291 : Row := makeRow 92263291 755820879871 [184526581, 188955219967] [0, 3, 7, 3, 11, 3, 109, 3, 7, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row1531 : Row := makeRow 1531 391935 [3061, 48991, 195967] [0, 3, 37, 3, 0, 3, 0] (by decide +kernel) (by decide +kernel)
private def row3937 : Row := makeRow 3937 1007871 [7873] [0, 3, 5, 3, 11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row70368542818303 : Row := makeRow 70368542818303 4503586740371391 [] [5, 3, 316321, 3, 5] (by decide +kernel) (by decide +kernel)
private def row4261379209 : Row := makeRow 4261379209 545456538751 [8522758417] [0, 3, 74887, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row8617631 : Row := makeRow 8617631 4412227071 [34470523] [3, 0, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1033 : Row := makeRow 1033 16924671 [8263] [5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 197, 3, 5] (by decide +kernel) (by decide +kernel)
private def row676854517 : Row := makeRow 676854517 693099025407 [21659344543] [401, 3, 5, 3, 0, 3, 5, 3, 19] (by decide +kernel) (by decide +kernel)
private def row23622320117 : Row := makeRow 23622320117 3096224742375423 [96757023199231] [3, 71719, 3, 7, 3, 23, 3, 97, 3, 7, 3, 0, 3, 383, 3, 7] (by decide +kernel) (by decide +kernel)
private def row1703923 : Row := makeRow 1703923 436204287 [13631383] [5, 3, 0, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row503809 : Row := makeRow 503809 64487551 [16121887] [13, 3, 857, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row16123903 : Row := makeRow 16123903 16510876671 [] [5, 3, 17, 3, 5, 3, 17737, 3, 5] (by decide +kernel) (by decide +kernel)
private def row17235317 : Row := makeRow 17235317 8824482303 [68941267, 275765071, 4412241151] [3, 0, 3, 0, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row574530539 : Row := makeRow 574530539 294159635967 [] [3, 5, 3, 20743, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row33548287 : Row := makeRow 33548287 8588361471 [] [397, 3, 5, 3, 1483, 3, 5] (by decide +kernel) (by decide +kernel)
private def row7445368831 : Row := makeRow 7445368831 60992461463551 [3812028841471, 15248115365887] [619, 3, 304217, 3, 11, 3, 1559, 3, 0, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row278524314241 : Row := makeRow 278524314241 18253369458098175 [2228194513927, 2281671182262271] [43, 3, 0, 3, 1783, 3, 11, 3, 152213, 3, 19, 3, 0, 3, 43] (by decide +kernel) (by decide +kernel)
private def row8588877823 : Row := makeRow 8588877823 70360087126015 [] [5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 102061, 3] (by decide +kernel) (by decide +kernel)
private def row18293 : Row := makeRow 18293 585375 [] [3, 7, 3, 487] (by decide +kernel) (by decide +kernel)
private def row81311053 : Row := makeRow 81311053 41631259135 [] [5, 3, 13, 3, 5, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row738191861 : Row := makeRow 738191861 377954232831 [] [3, 29, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row588658207 : Row := makeRow 588658207 75348250495 [18837062623] [7, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row13851913 : Row := makeRow 13851913 1773044863 [110815303] [5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1031669641 : Row := makeRow 1031669641 264107428095 [2063339281, 8253357127, 132053714047] [0, 3, 0, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row16182142969 : Row := makeRow 16182142969 8484103372931071 [32364285937, 2071314300031] [0, 3, 13, 3, 8821, 3, 0, 3, 57527, 3, 17, 3, 61, 3, 13, 3, 230303, 3] (by decide +kernel) (by decide +kernel)
private def row15803131 : Row := makeRow 15803131 16182406143 [31606261] [0, 3, 7, 3, 41, 3, 13, 3, 7] (by decide +kernel) (by decide +kernel)
private def row198989569 : Row := makeRow 198989569 101882659327 [25470664831] [73, 3, 109, 3, 7, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row33401 : Row := makeRow 33401 4377935871 [547241983] [3, 17, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2148211 : Row := makeRow 2148211 137485503 [] [97, 3, 31, 3, 7] (by decide +kernel) (by decide +kernel)
private def row18127 : Row := makeRow 18127 2320255 [] [7, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row11085007 : Row := makeRow 11085007 5675523583 [22170013] [0, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row559 : Row := makeRow 559 146538495 [1117, 71551, 4579327, 73269247] [0, 3, 17, 3, 31, 3, 0, 3, 569, 3, 17, 3, 0, 3, 19, 3, 0] (by decide +kernel) (by decide +kernel)
private def row40021 : Row := makeRow 40021 640335 [] [13, 3, 127] (by decide +kernel) (by decide +kernel)
private def row3137153 : Row := makeRow 3137153 12849778687 [200777791, 3212444671] [3, 71, 3, 19, 3, 0, 3, 151, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row13081 : Row := makeRow 13081 418591 [26161] [0, 3, 227, 3] (by decide +kernel) (by decide +kernel)
private def row128958847 : Row := makeRow 128958847 16506732415 [4126683103] [11, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row25100287 : Row := makeRow 25100287 6579889635327 [50200573] [0, 3, 5, 3, 7, 3, 5, 3, 569, 3, 5, 3, 17, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row73063 : Row := makeRow 73063 299266047 [149633023] [5, 3, 457, 3, 5, 3, 7, 3, 5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row86603 : Row := makeRow 86603 2771295 [1385647] [3, 13, 3, 0] (by decide +kernel) (by decide +kernel)
private def row292351 : Row := makeRow 292351 74841855 [9355231] [13, 3, 37, 3, 0, 3, 17] (by decide +kernel) (by decide +kernel)
private def row13393927 : Row := makeRow 13393927 3428845311 [428605663] [19, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row78691 : Row := makeRow 78691 80579583 [40289791] [7, 3, 17, 3, 227, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row6214878793 : Row := makeRow 6214878793 25456143536127 [] [5, 3, 71, 3, 5, 3, 7, 3, 5, 3, 22961] (by decide +kernel) (by decide +kernel)
private def row10487070361 : Row := makeRow 10487070361 671172503103 [] [157, 3, 19, 3, 53] (by decide +kernel) (by decide +kernel)
private def row36607 : Row := makeRow 36607 299884543 [] [7, 3, 5, 3, 11, 3, 5, 3, 991, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row12029753 : Row := makeRow 12029753 12318467071 [48119011] [3, 0, 3, 2153, 3, 7, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row23065823 : Row := makeRow 23065823 5904850687 [92263291, 1476212671] [3, 0, 3, 7, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row431488201 : Row := makeRow 431488201 883687835647 [] [7, 3, 17, 3, 97, 3, 7, 3, 632447, 3] (by decide +kernel) (by decide +kernel)
private def row100266031 : Row := makeRow 100266031 12834051967 [] [19, 3, 6599, 3, 29, 3] (by decide +kernel) (by decide +kernel)
private def row10241503 : Row := makeRow 10241503 5243649535 [] [5, 3, 37, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row338385301 : Row := makeRow 338385301 173253274111 [] [13, 3, 139, 3, 7, 3, 174091, 3] (by decide +kernel) (by decide +kernel)
private def row16248703 : Row := makeRow 16248703 4159667967 [2079833983] [5, 3, 2239, 3, 5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row6633216223 : Row := makeRow 6633216223 212262919135 [] [5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row11442827 : Row := makeRow 11442827 732340927 [] [3, 43, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row184613 : Row := makeRow 184613 23630463 [2953807] [3, 7, 3, 0, 3, 787] (by decide +kernel) (by decide +kernel)
private def row200777791 : Row := makeRow 200777791 105265386487807 [1606222327] [7, 3, 0, 3, 19, 3, 7, 3, 23, 3, 67, 3, 7, 3, 37, 3, 199, 3] (by decide +kernel) (by decide +kernel)
private def row17235151 : Row := makeRow 17235151 1103049663 [] [3851, 3, 2267, 3, 11] (by decide +kernel) (by decide +kernel)
private def row46875541493 : Row := makeRow 46875541493 3072035487285247 [3000034655551] [3, 153407, 3, 7, 3, 0, 3, 77029, 3, 7, 3, 13, 3, 653, 3] (by decide +kernel) (by decide +kernel)
private def row2952517 : Row := makeRow 2952517 48374038527 [] [47, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row37408297 : Row := makeRow 37408297 4903180304383 [1197065503] [6131, 3, 5, 3, 0, 3, 5, 3, 67, 3, 5, 3, 167, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row13371095299 : Row := makeRow 13371095299 855750099135 [] [23, 3, 43, 3, 7] (by decide +kernel) (by decide +kernel)
private def row7 : Row := makeRow 7 895 [13, 223] [0, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row770047 : Row := makeRow 770047 98566015 [] [271, 3, 5, 3, 29, 3] (by decide +kernel) (by decide +kernel)
private def row5968289 : Row := makeRow 5968289 6111527935 [95492623, 1527881983] [3, 5, 3, 0, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row132973 : Row := makeRow 132973 8510271 [] [5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row354865230215809 : Row := makeRow 354865230215809 5677843683452943 [] [109, 3, 487] (by decide +kernel) (by decide +kernel)
private def row532672417 : Row := makeRow 532672417 272728277503 [] [7, 3, 5, 3, 131, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row366215167 : Row := makeRow 366215167 375004331007 [] [2053, 3, 5, 3, 11, 3, 5, 3, 977] (by decide +kernel) (by decide +kernel)
private def row6152191 : Row := makeRow 6152191 50398748671 [49217527, 196870111, 12599687167] [19, 3, 0, 3, 0, 3, 13, 3, 1123, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row106483 : Row := makeRow 106483 27259647 [851863] [5, 3, 0, 3, 5, 3, 23] (by decide +kernel) (by decide +kernel)
private def row19673 : Row := makeRow 19673 2518143 [78691] [3, 0, 3, 53, 3, 11] (by decide +kernel) (by decide +kernel)
private def row128958721 : Row := makeRow 128958721 264107460607 [257917441, 4126679071] [0, 3, 24337, 3, 0, 3, 17, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row11169653 : Row := makeRow 11169653 1499165448208383 [44678611, 178714447, 714857791, 11712230064127, 749582724104191] [3, 0, 3, 0, 3, 0, 3, 47, 3, 19, 3, 13, 3, 41, 3, 59, 3, 53, 3, 0, 3, 351479, 3, 13, 3, 0] (by decide +kernel) (by decide +kernel)
private def row27399536767 : Row := makeRow 27399536767 876785176543 [] [149, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row68941267 : Row := makeRow 68941267 141191714815 [] [13331, 3, 5, 3, 11, 3, 5, 3, 521, 3] (by decide +kernel) (by decide +kernel)
private def row403 : Row := makeRow 403 412671 [] [5, 3, 11, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row26161 : Row := makeRow 26161 837151 [52321] [0, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row1564481 : Row := makeRow 1564481 6408114175 [] [3, 7, 3, 5, 3, 11369, 3, 5, 3, 61, 3] (by decide +kernel) (by decide +kernel)
private def row6417809407 : Row := makeRow 6417809407 1642959208191 [] [131, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row13631449 : Row := makeRow 13631449 223337660415 [436206367] [59, 3, 11, 3, 0, 3, 23, 3, 1367, 3, 37, 3, 11] (by decide +kernel) (by decide +kernel)
private def row10901 : Row := makeRow 10901 348831 [] [3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row275378143 : Row := makeRow 275378143 8812100575 [] [5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row1099364566081 : Row := makeRow 1099364566081 2251498631333887 [] [137, 3, 19, 3, 47, 3, 17, 3, 118273, 3] (by decide +kernel) (by decide +kernel)
private def row9995647 : Row := makeRow 9995647 639721407 [] [7, 3, 5, 3, 43] (by decide +kernel) (by decide +kernel)
private def row795955609 : Row := makeRow 795955609 407529271807 [] [13, 3, 7, 3, 2377, 3, 191953, 3] (by decide +kernel) (by decide +kernel)
private def row137882623 : Row := makeRow 137882623 141191805951 [] [5, 3, 37, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row5121397 : Row := makeRow 5121397 41954484223 [] [11, 3, 5, 3, 179, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row11687423 : Row := makeRow 11687423 373997535 [] [3, 107, 3, 79] (by decide +kernel) (by decide +kernel)
private def row17100677 : Row := makeRow 17100677 70044372991 [] [3, 83, 3, 13, 3, 79, 3, 47, 3, 19213, 3] (by decide +kernel) (by decide +kernel)
private def row93 : Row := makeRow 93 380927 [743, 1487, 11903, 95231] [5, 7, 0, 0, 5, 11, 0, 7, 5, 0, 7] (by decide +kernel) (by decide +kernel)
private def row160941223 : Row := makeRow 160941223 41200953087 [1287529783] [5, 3, 0, 3, 5, 3, 887] (by decide +kernel) (by decide +kernel)
private def row10745020801 : Row := makeRow 10745020801 343840665631 [] [7, 3, 59, 3] (by decide +kernel) (by decide +kernel)
private def row43313056417 : Row := makeRow 43313056417 2838564465344511 [] [13, 3, 5, 3, 1109, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5] (by decide +kernel) (by decide +kernel)
private def row49747297 : Row := makeRow 49747297 795956751 [] [11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row103129 : Row := makeRow 103129 3300127 [] [239, 3, 263, 3] (by decide +kernel) (by decide +kernel)
private def row4258959241633 : Row := makeRow 4258959241633 2180587131716095 [] [5, 3, 13, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row410732376217 : Row := makeRow 410732376217 13458878503878655 [] [13, 3, 5, 3, 7, 3, 5, 3, 373, 3, 5, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row96757023199231 : Row := makeRow 96757023199231 49539595878006271 [] [1356269, 3, 13, 3, 11, 3, 102929, 3] (by decide +kernel) (by decide +kernel)
private def row3451885033 : Row := makeRow 3451885033 27615080263 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row738196051 : Row := makeRow 738196051 47244547263 [] [67, 3, 53, 3, 11] (by decide +kernel) (by decide +kernel)
private def row33 : Row := makeRow 33 8447 [131, 263, 2111] [5, 0, 0, 17, 5, 0, 41] (by decide +kernel) (by decide +kernel)
private def row66545588299 : Row := makeRow 66545588299 1064729412783 [] [17, 3, 7] (by decide +kernel) (by decide +kernel)
private def row71167561 : Row := makeRow 71167561 4664037277695 [142335121, 36437791231, 145751164927, 583004659711] [0, 3, 229, 3, 23, 3, 17, 3, 0, 3, 0, 3, 0, 3, 17] (by decide +kernel) (by decide +kernel)
private def row12974497 : Row := makeRow 12974497 207591951 [] [7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row8522760577 : Row := makeRow 8522760577 272728338463 [] [61, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row11082401 : Row := makeRow 11082401 90787028991 [] [3, 19, 3, 5, 3, 7, 3, 5, 3, 409, 3, 5] (by decide +kernel) (by decide +kernel)
private def row106967076889 : Row := makeRow 106967076889 855736615111 [] [79, 3] (by decide +kernel) (by decide +kernel)
private def row2086379 : Row := makeRow 2086379 4272904191 [] [3, 5, 3, 11, 3, 5, 3, 2789, 3, 5] (by decide +kernel) (by decide +kernel)
private def row169212661 : Row := makeRow 169212661 10829610303 [1353701287] [13, 3, 0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row60677 : Row := makeRow 60677 3883327 [] [3, 163, 3, 79, 3] (by decide +kernel) (by decide +kernel)
private def row1287529783 : Row := makeRow 1287529783 82401906111 [] [5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row20143621 : Row := makeRow 20143621 322297935 [40287241] [0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row9492692983 : Row := makeRow 9492692983 2430129403647 [] [5, 3, 17, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row49718246923 : Row := makeRow 49718246923 795491950767 [397745975383] [5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row747994249 : Row := makeRow 747994249 1531892221951 [] [4253, 3, 59, 3, 7, 3, 79, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row4260888607 : Row := makeRow 4260888607 272696870847 [] [821, 3, 5, 3, 29] (by decide +kernel) (by decide +kernel)
private def row39 : Row := makeRow 39 319487 [311] [7, 5, 0, 7, 29, 5, 7, 67, 41, 5, 11, 31] (by decide +kernel) (by decide +kernel)
private def row5357 : Row := makeRow 5357 342847 [85711] [3, 7, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row388111 : Row := makeRow 388111 12419551 [776221, 3104887] [0, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row776221 : Row := makeRow 776221 99356287 [] [11, 3, 103, 3, 41, 3] (by decide +kernel) (by decide +kernel)
private def row274842779647 : Row := makeRow 274842779647 140719503179263 [] [13, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row441788876833 : Row := makeRow 441788876833 3619134479015935 [] [5, 3, 11, 3, 5, 3, 653, 3, 5, 3, 223, 3] (by decide +kernel) (by decide +kernel)
private def row519825433 : Row := makeRow 519825433 16634413855 [] [5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row11903 : Row := makeRow 11903 195018751 [3047167] [3, 47, 3, 43, 3, 281, 3, 0, 3, 11, 3, 23, 3] (by decide +kernel) (by decide +kernel)
private def row13631383 : Row := makeRow 13631383 218102127 [] [5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row26837 : Row := makeRow 26837 6870271 [107347, 1717567] [3, 0, 3, 107, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row31606261 : Row := makeRow 31606261 505700175 [63212521] [0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row55513 : Row := makeRow 55513 227381247 [] [5, 3, 11, 3, 5, 3, 157, 3, 5, 3, 19] (by decide +kernel) (by decide +kernel)
private def row9075209 : Row := makeRow 9075209 145203343 [] [3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row5414803861 : Row := makeRow 5414803861 43318430887 [] [29, 3] (by decide +kernel) (by decide +kernel)
private def row107347 : Row := makeRow 107347 13740415 [] [17, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row50200573 : Row := makeRow 50200573 12851346687 [] [5, 3, 17, 3, 5, 3, 5179] (by decide +kernel) (by decide +kernel)
private def row127640353 : Row := makeRow 127640353 65351860735 [] [5, 3, 7, 3, 5, 3, 419, 3] (by decide +kernel) (by decide +kernel)
private def row25667743897 : Row := makeRow 25667743897 1682161264033791 [210270158004223] [51839, 3, 5, 3, 1801913, 3, 5, 3, 587, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row230850059 : Row := makeRow 230850059 118195230207 [59097615103] [3, 5, 3, 2837, 3, 5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row167795604481 : Row := makeRow 167795604481 2749163183816703 [] [139459, 3, 7, 3, 11, 3, 1051, 3, 7, 3, 26321, 3, 29] (by decide +kernel) (by decide +kernel)
private def row1476392191 : Row := makeRow 1476392191 188978200447 [] [2113, 3, 7, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row1011396511 : Row := makeRow 1011396511 517835013631 [2022793021, 8091172087] [0, 3, 0, 3, 71, 3, 347, 3] (by decide +kernel) (by decide +kernel)
private def row110817773 : Row := makeRow 110817773 226954799103 [28369349887] [3, 1579, 3, 157, 3, 22381, 3, 0, 3, 50549] (by decide +kernel) (by decide +kernel)
private def row1103060981 : Row := makeRow 1103060981 282383611135 [] [3, 3769, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row339533 : Row := makeRow 339533 5562908671 [] [3, 277, 3, 151, 3, 13, 3, 1063, 3, 211, 3, 83, 3] (by decide +kernel) (by decide +kernel)
private def row1717537 : Row := makeRow 1717537 219844735 [] [23, 3, 5, 3, 61, 3] (by decide +kernel) (by decide +kernel)
private def row1606222327 : Row := makeRow 1606222327 102798228927 [] [11, 3, 5, 3, 3137] (by decide +kernel) (by decide +kernel)
private def row1169023 : Row := makeRow 1169023 149634943 [9352183] [5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1711498512769 : Row := makeRow 1711498512769 1752574477075455 [] [106649, 3, 43, 3, 61, 3, 13, 3, 3919] (by decide +kernel) (by decide +kernel)
private def row210296631099769 : Row := makeRow 210296631099769 3364746097596303 [] [7, 3, 83] (by decide +kernel) (by decide +kernel)
private def row165056252281 : Row := makeRow 165056252281 10817126549487615 [] [7, 3, 37, 3, 13, 3, 7, 3, 607, 3, 67, 3, 7, 3, 101] (by decide +kernel) (by decide +kernel)
private def row34067652857983 : Row := makeRow 34067652857983 69770553053149183 [] [5, 3, 191, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2929720831 : Row := makeRow 2929720831 93751066591 [] [1051, 3, 17183, 3] (by decide +kernel) (by decide +kernel)
private def row354631243 : Row := makeRow 354631243 11348199775 [] [5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row63212521 : Row := makeRow 63212521 505700167 [] [37, 3] (by decide +kernel) (by decide +kernel)
private def row2080387 : Row := makeRow 2080387 4260632575 [66572383] [113, 3, 5, 3, 0, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row129 : Row := makeRow 129 264191 [257, 1031, 2063, 4127, 33023, 66047] [0, 5, 0, 0, 0, 5, 11, 0, 0, 5] (by decide +kernel) (by decide +kernel)
private def row33268637323 : Row := makeRow 33268637323 1064596394335 [] [5, 3, 31, 3] (by decide +kernel) (by decide +kernel)
private def row13629811 : Row := makeRow 13629811 218076975 [109038487] [6803, 3, 0] (by decide +kernel) (by decide +kernel)
private def row6996643 : Row := makeRow 6996643 223892575 [] [5, 3, 43, 3] (by decide +kernel) (by decide +kernel)
private def row50200543 : Row := makeRow 50200543 401604343 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1687243 : Row := makeRow 1687243 107983551 [] [5, 3, 101, 3, 5] (by decide +kernel) (by decide +kernel)
private def row6487249 : Row := makeRow 6487249 103795983 [12974497] [0, 3, 17] (by decide +kernel) (by decide +kernel)
private def row22339327 : Row := makeRow 22339327 178714615 [44678653] [0, 3] (by decide +kernel) (by decide +kernel)
private def row44678653 : Row := makeRow 44678653 357429223 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row71551 : Row := makeRow 71551 1144815 [] [7, 3, 11] (by decide +kernel) (by decide +kernel)
private def row517 : Row := makeRow 517 264703 [1033] [0, 3, 5, 3, 71, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1039786243 : Row := makeRow 1039786243 8318289943 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row3436003 : Row := makeRow 3436003 439808383 [] [5, 3, 67, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row95492623 : Row := makeRow 95492623 48892222975 [] [5, 3, 13, 3, 5, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row1353546367 : Row := makeRow 1353546367 173253934975 [] [17, 3, 5, 3, 31, 3] (by decide +kernel) (by decide +kernel)
private def row1396373 : Row := makeRow 1396373 44683935 [] [3, 3433, 3, 19] (by decide +kernel) (by decide +kernel)
private def row22170013 : Row := makeRow 22170013 177360103 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row417307377435001 : Row := makeRow 417307377435001 13353836077920031 [3338459019480007] [7, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row1495981091 : Row := makeRow 1495981091 382971159295 [5983924363] [3, 0, 3, 5, 3, 1279, 3] (by decide +kernel) (by decide +kernel)
private def row4308203 : Row := makeRow 4308203 4411599871 [17232811] [3, 0, 3, 7, 3, 18013, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row216449 : Row := makeRow 216449 55410943 [3463183] [3, 5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row10487133823 : Row := makeRow 10487133823 335588282335 [] [5, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row200801921 : Row := makeRow 200801921 6425661471 [] [3, 83, 3, 5] (by decide +kernel) (by decide +kernel)
private def row48119011 : Row := makeRow 48119011 1539808351 [] [11, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row3463183 : Row := makeRow 3463183 221643711 [] [5, 3, 41, 3, 5] (by decide +kernel) (by decide +kernel)
private def row183 : Row := makeRow 183 2927 [] [5, 17, 7] (by decide +kernel) (by decide +kernel)
private def row6814873 : Row := makeRow 6814873 223309758463 [] [5, 3, 17, 3, 5, 3, 271, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row628717 : Row := makeRow 628717 20118943 [] [23, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1606405793 : Row := makeRow 1606405793 12851246343 [] [3, 11] (by decide +kernel) (by decide +kernel)
private def row255311743 : Row := makeRow 255311743 16339951551 [] [5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row137437872127 : Row := makeRow 137437872127 2199005954031 [] [11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row9352183 : Row := makeRow 9352183 9576635391 [] [5, 3, 7, 3, 5, 3, 349, 3, 5] (by decide +kernel) (by decide +kernel)
private def row266827 : Row := makeRow 266827 4269231 [] [19, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2203019263 : Row := makeRow 2203019263 17624154103 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row10164043 : Row := makeRow 10164043 20815960063 [] [5, 3, 7, 3, 5, 3, 13, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row1429716991 : Row := makeRow 1429716991 366007549695 [183003774847] [283, 3, 461, 3, 11, 3, 0] (by decide +kernel) (by decide +kernel)
private def row74153123 : Row := makeRow 74153123 593224983 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row47660713 : Row := makeRow 47660713 97609140223 [] [5, 3, 37, 3, 5, 3, 199, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row8263 : Row := makeRow 8263 264415 [66103] [5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row21147871 : Row := makeRow 21147871 5413854975 [676731871] [223, 3, 83, 3, 0, 3, 11] (by decide +kernel) (by decide +kernel)
private def row5921 : Row := makeRow 5921 378943 [] [3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row40287241 : Row := makeRow 40287241 322297927 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row77764019886443 : Row := makeRow 77764019886443 2488448636366175 [] [3, 7, 3, 1249] (by decide +kernel) (by decide +kernel)
private def row33273350167 : Row := makeRow 33273350167 17035955285503 [] [283, 3, 5, 3, 19, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2022788527 : Row := makeRow 2022788527 32364616431 [] [7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row110815303 : Row := makeRow 110815303 7092179391 [] [5, 3, 1741, 3, 5] (by decide +kernel) (by decide +kernel)
private def row381 : Row := makeRow 381 6095 [761, 1523] [0, 0, 11] (by decide +kernel) (by decide +kernel)
private def row8261 : Row := makeRow 8261 264351 [] [3, 173, 3, 5] (by decide +kernel) (by decide +kernel)
private def row23311 : Row := makeRow 23311 5967615 [745951] [23, 3, 7, 3, 0, 3, 59] (by decide +kernel) (by decide +kernel)
private def row4213 : Row := makeRow 4213 67407 [33703] [5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row17020441 : Row := makeRow 17020441 136163527 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row4302847 : Row := makeRow 4302847 137691103 [] [31, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row100126211 : Row := makeRow 100126211 6408077503 [400504843] [3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row103789759 : Row := makeRow 103789759 13285089151 [3321272287] [641, 3, 11, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row67331 : Row := makeRow 67331 1077295 [] [3, 29, 3] (by decide +kernel) (by decide +kernel)
private def row9418531201 : Row := makeRow 9418531201 38578303799295 [] [701, 3, 31, 3, 7, 3, 17, 3, 11, 3, 7] (by decide +kernel) (by decide +kernel)
private def row1149071251 : Row := makeRow 1149071251 36770280031 [] [17, 3, 71, 3] (by decide +kernel) (by decide +kernel)
private def row133093392739 : Row := makeRow 133093392739 68143817082367 [] [23, 3, 1789, 3, 11, 3, 43, 3] (by decide +kernel) (by decide +kernel)
private def row551524853 : Row := makeRow 551524853 1129522898943 [35297590591] [3, 79, 3, 13, 3, 0, 3, 479, 3, 43] (by decide +kernel) (by decide +kernel)
private def row34201343 : Row := makeRow 34201343 547221487 [] [3, 61, 3] (by decide +kernel) (by decide +kernel)
private def row6417797167 : Row := makeRow 6417797167 205369509343 [] [184879, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row33272825881 : Row := makeRow 33272825881 1064730428191 [] [23, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row1861351423 : Row := makeRow 1861351423 476505964287 [] [5, 3, 7, 3, 5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row51342474751 : Row := makeRow 51342474751 410739798007 [] [81049, 3] (by decide +kernel) (by decide +kernel)
private def row1353538177 : Row := makeRow 1353538177 10828305415 [] [107, 3] (by decide +kernel) (by decide +kernel)
private def row275765071 : Row := makeRow 275765071 141191716351 [] [282691, 3, 7, 3, 11, 3, 23, 3] (by decide +kernel) (by decide +kernel)
private def row3047167 : Row := makeRow 3047167 780074751 [97509343] [7, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row5503 : Row := makeRow 5503 44023 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1476893 : Row := makeRow 1476893 47260575 [] [3, 47, 3, 263] (by decide +kernel) (by decide +kernel)
private def row86637542911 : Row := makeRow 86637542911 693100343287 [] [19, 3] (by decide +kernel) (by decide +kernel)
private def row3873 : Row := makeRow 3873 247871 [30983, 61967] [5, 7, 0, 0, 5] (by decide +kernel) (by decide +kernel)
private def row1289191807 : Row := makeRow 1289191807 82508275647 [] [13, 3, 5, 3, 3559] (by decide +kernel) (by decide +kernel)
private def row2063339281 : Row := makeRow 2063339281 264107427967 [66026856991] [23, 3, 17, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row2354632831 : Row := makeRow 2354632831 37674125295 [] [5233, 3, 13] (by decide +kernel) (by decide +kernel)
private def row126423757 : Row := makeRow 126423757 16182240895 [4045560223] [1999, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row186997477 : Row := makeRow 186997477 11967838527 [] [5431, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row7623997699307 : Row := makeRow 7623997699307 1951743411022591 [] [3, 59, 3, 31, 3, 709, 3] (by decide +kernel) (by decide +kernel)
private def row3063767456651 : Row := makeRow 3063767456651 3137297875610623 [] [3, 173, 3, 5, 3, 61, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row99437328121 : Row := makeRow 99437328121 1629181183934463 [203647647991807, 814590591967231] [7489, 3, 41, 3, 11, 3, 91141, 3, 280183, 3, 0, 3, 0] (by decide +kernel) (by decide +kernel)
private def row354864214938241 : Row := makeRow 354864214938241 11355654878023711 [709728429876481] [0, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row5718867967 : Row := makeRow 5718867967 366007549887 [] [13, 3, 5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row8091172087 : Row := makeRow 8091172087 1035670027135 [] [401, 3, 5, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row115425601 : Row := makeRow 115425601 118195815423 [] [7, 3, 13, 3, 307, 3, 7, 3, 179] (by decide +kernel) (by decide +kernel)
private def row21728821 : Row := makeRow 21728821 695322271 [43457641, 173830567] [0, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row511829 : Row := makeRow 511829 262056447 [8189263] [3, 5, 3, 0, 3, 5, 3, 6263] (by decide +kernel) (by decide +kernel)
private def row8189263 : Row := makeRow 8189263 2096451327 [] [5, 3, 29, 3, 5, 3, 43] (by decide +kernel) (by decide +kernel)
private def row21 : Row := makeRow 21 335 [41, 83, 167] [0, 0, 0] (by decide +kernel) (by decide +kernel)
private def row41 : Row := makeRow 41 655 [163] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row37486591 : Row := makeRow 37486591 149946363 [74973181] [0] (by decide +kernel) (by decide +kernel)
private def row6331 : Row := makeRow 6331 3241471 [50647, 202591, 810367] [11, 3, 0, 3, 0, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row142335121 : Row := makeRow 142335121 9109447743 [1138680967] [23, 3, 0, 3, 19] (by decide +kernel) (by decide +kernel)
private def row1388719663 : Row := makeRow 1388719663 11109757303 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1714422271 : Row := makeRow 1714422271 13715378167 [] [113, 3] (by decide +kernel) (by decide +kernel)
private def row894421583 : Row := makeRow 894421583 14310745327 [] [3, 2137, 3] (by decide +kernel) (by decide +kernel)
private def row2063599903 : Row := makeRow 2063599903 16508799223 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row2772379159201 : Row := makeRow 2772379159201 177432266188863 [] [19, 3, 7, 3, 43] (by decide +kernel) (by decide +kernel)
private def row203647647991807 : Row := makeRow 203647647991807 3258362367868911 [407295295983613] [0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row311058526896127 : Row := makeRow 311058526896127 2488468215169015 [] [17, 3] (by decide +kernel) (by decide +kernel)
private def row704185691372161 : Row := makeRow 704185691372161 11266971061954575 [] [367, 3, 77171] (by decide +kernel) (by decide +kernel)
private def row369095837 : Row := makeRow 369095837 23622133567 [] [3, 4451, 3, 2767, 3] (by decide +kernel) (by decide +kernel)
private def row5905534877 : Row := makeRow 5905534877 377954232127 [] [3, 173, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row186449 : Row := makeRow 186449 2983183 [] [3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row671 : Row := makeRow 671 21471 [2683] [3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row4788846463 : Row := makeRow 4788846463 76621543407 [38310771703] [5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row1197065503 : Row := makeRow 1197065503 1225795075071 [] [5, 3, 11, 3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row720763 : Row := makeRow 720763 92257663 [] [5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2175984373 : Row := makeRow 2175984373 278525999743 [] [5, 3, 113, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row188955219967 : Row := makeRow 188955219967 755820879867 [] [13] (by decide +kernel) (by decide +kernel)
private def row6416989261 : Row := makeRow 6416989261 205343656351 [] [7, 3, 83, 3] (by decide +kernel) (by decide +kernel)
private def row9491590691 : Row := makeRow 9491590691 303730902111 [] [3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row5983924363 : Row := makeRow 5983924363 382971159231 [] [5, 3, 18127, 3, 5] (by decide +kernel) (by decide +kernel)
private def row43457641 : Row := makeRow 43457641 2781289023 [] [67, 3, 11, 3, 29] (by decide +kernel) (by decide +kernel)
private def row721669 : Row := makeRow 721669 184747263 [23093407] [7, 3, 73, 3, 0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row9 : Row := makeRow 9 287 [17, 71] [0, 5, 0, 11] (by decide +kernel) (by decide +kernel)
private def row851863 : Row := makeRow 851863 54519231 [] [5, 3, 7151, 3, 5] (by decide +kernel) (by decide +kernel)
private def row6815731 : Row := makeRow 6815731 54525847 [] [557, 3] (by decide +kernel) (by decide +kernel)
private def row9355231 : Row := makeRow 9355231 74841847 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row109303 : Row := makeRow 109303 55963135 [] [5, 3, 11, 3, 5, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row3193 : Row := makeRow 3193 204351 [] [5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row232669183 : Row := makeRow 232669183 119126621695 [1861353463] [5, 3, 0, 3, 5, 3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row588324472579 : Row := makeRow 588324472579 37652766245055 [] [7, 3, 151, 3, 71161] (by decide +kernel) (by decide +kernel)
private def row32364285937 : Row := makeRow 32364285937 258914287495 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row35297590591 : Row := makeRow 35297590591 18072366382591 [] [7, 3, 100447, 3, 11, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row2022793021 : Row := makeRow 2022793021 517835013375 [64729376671] [7, 3, 11, 3, 0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row862975579 : Row := makeRow 862975579 27615218527 [] [7, 3, 6581, 3] (by decide +kernel) (by decide +kernel)
private def row55230172873 : Row := makeRow 55230172873 441841382983 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row443287289 : Row := makeRow 443287289 7092596623 [] [3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row6871997 : Row := makeRow 6871997 109951951 [27487987] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row23630321 : Row := makeRow 23630321 189042567 [] [3, 23] (by decide +kernel) (by decide +kernel)
private def row9072529 : Row := makeRow 9072529 37161078783 [4645134847, 18580539391] [7, 3, 599, 3, 13, 3, 7, 3, 0, 3, 0] (by decide +kernel) (by decide +kernel)
private def row1457 : Row := makeRow 1457 372991 [5827, 23311] [3, 0, 3, 0, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row20148637 : Row := makeRow 20148637 5158051071 [] [877, 3, 5, 3, 31, 3, 5] (by decide +kernel) (by decide +kernel)
private def row25034561 : Row := makeRow 25034561 801105951 [] [3, 37, 3, 5] (by decide +kernel) (by decide +kernel)
private def row12254992325761 : Row := makeRow 12254992325761 196079877212175 [] [3329899, 3, 53] (by decide +kernel) (by decide +kernel)
private def row266153537953 : Row := makeRow 266153537953 2180329782910975 [34067652857983] [5, 3, 842339, 3, 5, 3, 0, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row210296029436281 : Row := makeRow 210296029436281 6729472941960991 [] [149, 3, 191, 3] (by decide +kernel) (by decide +kernel)
private def row34470523 : Row := makeRow 34470523 2206113471 [] [5, 3, 113, 3, 5] (by decide +kernel) (by decide +kernel)
private def row106967140351 : Row := makeRow 106967140351 1711474245615 [] [17, 3, 7] (by decide +kernel) (by decide +kernel)
private def row309 : Row := makeRow 309 4943 [617] [0, 5, 7] (by decide +kernel) (by decide +kernel)
private def row33023 : Row := makeRow 33023 528367 [] [3, 31, 3] (by decide +kernel) (by decide +kernel)
private def row154739 : Row := makeRow 154739 158452735 [39613183] [3, 5, 3, 7, 3, 5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row141 : Row := makeRow 141 563 [281] [0] (by decide +kernel) (by decide +kernel)
private def row131 : Row := makeRow 131 4191 [523] [3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row7755037 : Row := makeRow 7755037 62040295 [] [23, 3] (by decide +kernel) (by decide +kernel)
private def row54493183 : Row := makeRow 54493183 6975127423 [] [5, 3, 79, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2224129 : Row := makeRow 2224129 35586063 [] [11, 3, 383] (by decide +kernel) (by decide +kernel)
private def row8538337 : Row := makeRow 8538337 273226783 [] [113, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2712391 : Row := makeRow 2712391 347186047 [86796511] [229, 3, 41, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row410738229247 : Row := makeRow 410738229247 105148986687231 [13143623335903] [97, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1353701287 : Row := makeRow 1353701287 21659220591 [2707402573] [0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2707402573 : Row := makeRow 2707402573 21659220583 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row89357213 : Row := makeRow 89357213 714857703 [] [3, 13] (by decide +kernel) (by decide +kernel)
private def row2354647691 : Row := makeRow 2354647691 150697452223 [] [3, 617, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row136804019 : Row := makeRow 136804019 140087315455 [] [3, 5, 3, 43, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row23622252533 : Row := makeRow 23622252533 3096215884005375 [6047296648447] [3, 80513, 3, 13, 3, 29, 3, 0, 3, 271, 3, 229, 3, 641, 3, 13] (by decide +kernel) (by decide +kernel)
private def row210270158004223 : Row := makeRow 210270158004223 1682161264033783 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row44678611 : Row := makeRow 44678611 178714443 [] [31] (by decide +kernel) (by decide +kernel)
private def row1279441561 : Row := makeRow 1279441561 81884259903 [] [19, 3, 89, 3, 43] (by decide +kernel) (by decide +kernel)
private def row9763 : Row := makeRow 9763 156207 [] [5, 3, 83] (by decide +kernel) (by decide +kernel)
private def row109951657 : Row := makeRow 109951657 225180993535 [] [7, 3, 5, 3, 59, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row3407443 : Row := makeRow 3407443 109038175 [] [5, 3, 53, 3] (by decide +kernel) (by decide +kernel)
private def row186521 : Row := makeRow 186521 11937343 [] [3, 13, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row519962623 : Row := makeRow 519962623 8319401967 [4159700983] [5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row216403 : Row := makeRow 216403 1731223 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row4126683103 : Row := makeRow 4126683103 33013464823 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row841186524790783 : Row := makeRow 841186524790783 53835937586610111 [] [5, 3, 1291, 3, 5] (by decide +kernel) (by decide +kernel)
private def row23434875787 : Row := makeRow 23434875787 374958012591 [] [1879, 3, 5] (by decide +kernel) (by decide +kernel)
private def row135999103 : Row := makeRow 135999103 1087992823 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1464680459 : Row := makeRow 1464680459 93739549375 [] [3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row1333 : Row := makeRow 1333 341247 [10663] [5, 3, 0, 3, 5, 3, 97] (by decide +kernel) (by decide +kernel)
private def row66047 : Row := makeRow 66047 528375 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row49203337 : Row := makeRow 49203337 393626695 [] [23, 3] (by decide +kernel) (by decide +kernel)
private def row64979203 : Row := makeRow 64979203 519833623 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row793 : Row := makeRow 793 12687 [6343] [5, 3, 0] (by decide +kernel) (by decide +kernel)
private def row34414591 : Row := makeRow 34414591 8810135295 [] [17957, 3, 7, 3, 127, 3, 691] (by decide +kernel) (by decide +kernel)
private def row25954441 : Row := makeRow 25954441 1661084223 [] [71, 3, 11, 3, 7] (by decide +kernel) (by decide +kernel)
private def row65565007 : Row := makeRow 65565007 1049040111 [] [7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1138680967 : Row := makeRow 1138680967 18218895471 [] [7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row6924793 : Row := makeRow 6924793 110796687 [] [5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row110789921 : Row := makeRow 110789921 14181109887 [] [3, 809, 3, 5, 3, 881] (by decide +kernel) (by decide +kernel)
private def row400504843 : Row := makeRow 400504843 6408077487 [] [5, 3, 3313] (by decide +kernel) (by decide +kernel)
private def row407295295983613 : Row := makeRow 407295295983613 3258362367868903 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row33273151843 : Row := makeRow 33273151843 1064740858975 [] [5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row27615079441 : Row := makeRow 27615079441 883682542111 [] [347, 3, 1031, 3] (by decide +kernel) (by decide +kernel)
private def row8545356413 : Row := makeRow 8545356413 273451405215 [34181425651] [3, 0, 3, 13] (by decide +kernel) (by decide +kernel)
private def row69631119049 : Row := makeRow 69631119049 278524476195 [] [233] (by decide +kernel) (by decide +kernel)
private def row12735340417 : Row := makeRow 12735340417 101882723335 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row4579327 : Row := makeRow 4579327 73269231 [] [7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row30983 : Row := makeRow 30983 495727 [123931] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row123931 : Row := makeRow 123931 991447 [] [71, 3] (by decide +kernel) (by decide +kernel)
private def row77 : Row := makeRow 77 615 [307] [3, 0] (by decide +kernel) (by decide +kernel)
private def row523 : Row := makeRow 523 8367 [] [5, 3, 47] (by decide +kernel) (by decide +kernel)
private def row611 : Row := makeRow 611 39103 [] [3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2483 : Row := makeRow 2483 19863 [9931] [3, 0] (by decide +kernel) (by decide +kernel)
private def row5423491 : Row := makeRow 5423491 694206847 [10846981, 173551711] [0, 3, 11, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row202591 : Row := makeRow 202591 3241455 [] [7, 3, 277] (by decide +kernel) (by decide +kernel)
private def row16121761 : Row := makeRow 16121761 257948175 [] [181, 3, 11] (by decide +kernel) (by decide +kernel)
private def row68307331 : Row := makeRow 68307331 546458647 [136614661] [0, 3] (by decide +kernel) (by decide +kernel)
private def row655534849 : Row := makeRow 655534849 5244278791 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row8253357127 : Row := makeRow 8253357127 264107428063 [] [61, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row562879086460927 : Row := makeRow 562879086460927 2251516345843707 [] [79] (by decide +kernel) (by decide +kernel)
private def row709728429876481 : Row := makeRow 709728429876481 45422619512094783 [22711309756047391] [985871, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row11811066773 : Row := makeRow 11811066773 94488534183 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row8318158873 : Row := makeRow 8318158873 133090541967 [] [5, 3, 2753] (by decide +kernel) (by decide +kernel)
private def row23437724651 : Row := makeRow 23437724651 187501797207 [] [3, 29] (by decide +kernel) (by decide +kernel)
private def row82529017033 : Row := makeRow 82529017033 10563714180223 [] [5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row17232811 : Row := makeRow 17232811 8823199231 [] [2003, 3, 7, 3, 13, 3, 37, 3] (by decide +kernel) (by decide +kernel)
private def row129950473 : Row := makeRow 129950473 4158415135 [1039603783] [5, 3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row1103093273 : Row := makeRow 1103093273 8824746183 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row17329 : Row := makeRow 17329 554527 [] [7, 3, 157, 3] (by decide +kernel) (by decide +kernel)
private def row1651 : Row := makeRow 1651 26415 [3301] [0, 3, 47] (by decide +kernel) (by decide +kernel)
private def row3301 : Row := makeRow 3301 26407 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row16634350393 : Row := makeRow 16634350393 266149606287 [] [5, 3, 107] (by decide +kernel) (by decide +kernel)
private def row6872401 : Row := makeRow 6872401 219916831 [] [7, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row1171313 : Row := makeRow 1171313 37482015 [18741007] [3, 17, 3, 0] (by decide +kernel) (by decide +kernel)
private def row23281 : Row := makeRow 23281 372495 [186247] [101, 3, 0] (by decide +kernel) (by decide +kernel)
private def row3405823 : Row := makeRow 3405823 27246583 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row13663 : Row := makeRow 13663 1748863 [109303] [5, 3, 0, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row3104887 : Row := makeRow 3104887 24839095 [6209773] [0, 3] (by decide +kernel) (by decide +kernel)
private def row290047 : Row := makeRow 290047 2320375 [580093] [0, 3] (by decide +kernel) (by decide +kernel)
private def row17211391 : Row := makeRow 17211391 550764511 [] [281, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row31562177 : Row := makeRow 31562177 2019979327 [] [3, 13, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row2178464383 : Row := makeRow 2178464383 17427715063 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row5859396587 : Row := makeRow 5859396587 187500690783 [] [3, 7, 3, 55997] (by decide +kernel) (by decide +kernel)
private def row366169067 : Row := makeRow 366169067 187478562303 [] [3, 1279, 3, 107, 3, 126943, 3, 20921] (by decide +kernel) (by decide +kernel)
private def row4126679071 : Row := makeRow 4126679071 66026865135 [33013432567] [7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row118128105554623 : Row := makeRow 118128105554623 1890049688873967 [] [5, 3, 31] (by decide +kernel) (by decide +kernel)
private def row46843022679727 : Row := makeRow 46843022679727 5995906903005055 [] [29, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row80593921 : Row := makeRow 80593921 644751367 [] [23, 3] (by decide +kernel) (by decide +kernel)
private def row4709297353 : Row := makeRow 4709297353 18837189411 [] [5] (by decide +kernel) (by decide +kernel)
private def row66537591961 : Row := makeRow 66537591961 532300735687 [] [79, 3] (by decide +kernel) (by decide +kernel)
private def row17648975861 : Row := makeRow 17648975861 282383613775 [] [3, 13, 3] (by decide +kernel) (by decide +kernel)
private def row732340801 : Row := makeRow 732340801 5858726407 [1464681601] [0, 3] (by decide +kernel) (by decide +kernel)
private def row1464681601 : Row := makeRow 1464681601 5858726403 [2929363201] [0] (by decide +kernel) (by decide +kernel)
private def row48991 : Row := makeRow 48991 391927 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row61967 : Row := makeRow 61967 495735 [] [3, 311] (by decide +kernel) (by decide +kernel)
private def row83 : Row := makeRow 83 663 [331] [3, 0] (by decide +kernel) (by decide +kernel)
private def row429 : Row := makeRow 429 3431 [857] [0, 5] (by decide +kernel) (by decide +kernel)
private def row109051903 : Row := makeRow 109051903 1744830447 [] [5, 3, 547] (by decide +kernel) (by decide +kernel)
private def row18743153 : Row := makeRow 18743153 149945223 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row37481873 : Row := makeRow 37481873 149927491 [] [3] (by decide +kernel) (by decide +kernel)
private def row4645134847 : Row := makeRow 4645134847 74322157551 [] [6067, 3, 5] (by decide +kernel) (by decide +kernel)
private def row66103 : Row := makeRow 66103 528823 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row745951 : Row := makeRow 745951 23870431 [] [73, 3, 463, 3] (by decide +kernel) (by decide +kernel)
private def row2146933 : Row := makeRow 2146933 1099229695 [17175463] [5, 3, 0, 3, 5, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row4294434817 : Row := makeRow 4294434817 4397501252607 [] [1447, 3, 5, 3, 7817, 3, 5, 3, 7] (by decide +kernel) (by decide +kernel)
private def row43307 : Row := makeRow 43307 346455 [] [3, 311] (by decide +kernel) (by decide +kernel)
private def row428605663 : Row := makeRow 428605663 6857690607 [] [5, 3, 13] (by decide +kernel) (by decide +kernel)
private def row865601 : Row := makeRow 865601 13849615 [] [3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row200277443 : Row := makeRow 200277443 3204439087 [] [3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row3321272287 : Row := makeRow 3321272287 13285089147 [] [7] (by decide +kernel) (by decide +kernel)
private def row13143623335903 : Row := makeRow 13143623335903 210297973374447 [] [5, 3, 617] (by decide +kernel) (by decide +kernel)
private def row732336737 : Row := makeRow 732336737 93739102335 [11717387791] [3, 89849, 3, 0, 3, 571] (by decide +kernel) (by decide +kernel)
private def row68941037 : Row := makeRow 68941037 275764147 [] [3] (by decide +kernel) (by decide +kernel)
private def row10405203091 : Row := makeRow 10405203091 166483249455 [20810406181] [0, 3, 19433] (by decide +kernel) (by decide +kernel)
private def row64729376671 : Row := makeRow 64729376671 1035670026735 [] [1447, 3, 7] (by decide +kernel) (by decide +kernel)
private def row547241983 : Row := makeRow 547241983 4377935863 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1677 : Row := makeRow 1677 429311 [] [7, 19, 5, 7, 103, 11, 5] (by decide +kernel) (by decide +kernel)
private def row45088639 : Row := makeRow 45088639 2885672895 [] [113, 3, 7, 3, 13] (by decide +kernel) (by decide +kernel)
private def row5461 : Row := makeRow 5461 43687 [] [67, 3] (by decide +kernel) (by decide +kernel)
private def row1117 : Row := makeRow 1117 71487 [] [7, 3, 5, 3, 31] (by decide +kernel) (by decide +kernel)
private def row71 : Row := makeRow 71 283 [] [3] (by decide +kernel) (by decide +kernel)
private def row311 : Row := makeRow 311 9951 [] [3, 11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row4433 : Row := makeRow 4433 70927 [] [3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row98434321 : Row := makeRow 98434321 3149898271 [] [5351, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row94521739 : Row := makeRow 94521739 387161042943 [48395130367] [7, 3, 4751, 3, 37, 3, 7, 3, 0, 3, 89] (by decide +kernel) (by decide +kernel)
private def row54525523 : Row := makeRow 54525523 223336542207 [436204183] [5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 461] (by decide +kernel) (by decide +kernel)
private def row27487987 : Row := makeRow 27487987 219903895 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row2979217 : Row := makeRow 2979217 190669887 [] [13, 3, 5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row6721 : Row := makeRow 6721 26883 [13441] [0] (by decide +kernel) (by decide +kernel)
private def row6986263 : Row := makeRow 6986263 447120831 [55890103] [5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row68816581 : Row := makeRow 68816581 1101065295 [] [10069, 3, 7] (by decide +kernel) (by decide +kernel)
private def row2683 : Row := makeRow 2683 42927 [] [5, 3, 13] (by decide +kernel) (by decide +kernel)
private def row8169964321 : Row := makeRow 8169964321 1045755433087 [] [17, 3, 7, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row2394418729 : Row := makeRow 2394418729 4903769556991 [] [17, 3, 23, 3, 11, 3, 41, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row803110019 : Row := makeRow 803110019 6424880151 [] [3, 5] (by decide +kernel) (by decide +kernel)
private def row511837 : Row := makeRow 511837 2047347 [] [7] (by decide +kernel) (by decide +kernel)
private def row65131 : Row := makeRow 65131 260523 [130261] [0] (by decide +kernel) (by decide +kernel)
private def row550756351 : Row := makeRow 550756351 8812101615 [4406050807] [15299, 3, 0] (by decide +kernel) (by decide +kernel)
private def row130231 : Row := makeRow 130231 1041847 [260461] [0, 3] (by decide +kernel) (by decide +kernel)
private def row257917441 : Row := makeRow 257917441 2063339527 [] [421, 3] (by decide +kernel) (by decide +kernel)
private def row2112861765631 : Row := makeRow 2112861765631 135223153000383 [67611576500191] [881, 3, 7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row1418545931 : Row := makeRow 1418545931 181573879167 [] [3, 13, 3, 5, 3, 67] (by decide +kernel) (by decide +kernel)
private def row46848551657963 : Row := makeRow 46848551657963 1499153653054815 [749576826527407] [3, 17, 3, 0] (by decide +kernel) (by decide +kernel)
private def row18826483640459 : Row := makeRow 18826483640459 1204894952989375 [] [3, 5, 3, 103, 3] (by decide +kernel) (by decide +kernel)
private def row1845751649291 : Row := makeRow 1845751649291 945024844436991 [118128105554623] [3, 43, 3, 5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row12093010226891 : Row := makeRow 12093010226891 1547905309042047 [] [3, 31, 3, 5, 3, 37] (by decide +kernel) (by decide +kernel)
private def row4859677645163 : Row := makeRow 4859677645163 1244077477161727 [] [3, 31, 3, 17, 3, 23, 3] (by decide +kernel) (by decide +kernel)
private def row476443620587 : Row := makeRow 476443620587 1951513069924351 [] [3, 2801, 3, 7, 3, 13, 3, 19, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row732428939 : Row := makeRow 732428939 93750904191 [] [3, 5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row51335389867 : Row := makeRow 51335389867 205341559467 [102670779733] [0] (by decide +kernel) (by decide +kernel)
private def row274842255427 : Row := makeRow 274842255427 1099369021707 [] [1451] (by decide +kernel) (by decide +kernel)
private def row11125391983 : Row := makeRow 11125391983 178006271727 [] [5, 3, 3407] (by decide +kernel) (by decide +kernel)
private def row70595903477 : Row := makeRow 70595903477 282383613907 [] [3] (by decide +kernel) (by decide +kernel)
private def row2021 : Row := makeRow 2021 16167 [] [3, 59] (by decide +kernel) (by decide +kernel)
private def row163 : Row := makeRow 163 1303 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1023 : Row := makeRow 1023 4091 [] [5] (by decide +kernel) (by decide +kernel)
private def row11815219 : Row := makeRow 11815219 189043503 [] [109, 3, 17] (by decide +kernel) (by decide +kernel)
private def row639721459 : Row := makeRow 639721459 327537387007 [5117771671] [7699, 3, 0, 3, 10499, 3, 109, 3] (by decide +kernel) (by decide +kernel)
private def row13429 : Row := makeRow 13429 429727 [] [107, 3, 53, 3] (by decide +kernel) (by decide +kernel)
private def row17701 : Row := makeRow 17701 283215 [35401] [0, 3, 19] (by decide +kernel) (by decide +kernel)
private def row35401 : Row := makeRow 35401 283207 [] [101, 3] (by decide +kernel) (by decide +kernel)
private def row7766609 : Row := makeRow 7766609 31066435 [] [3] (by decide +kernel) (by decide +kernel)
private def row27241603 : Row := makeRow 27241603 435865647 [] [5, 3, 313] (by decide +kernel) (by decide +kernel)
private def row114633010729 : Row := makeRow 114633010729 3668256343327 [] [11, 3, 317, 3] (by decide +kernel) (by decide +kernel)
private def row126578677 : Row := makeRow 126578677 2025258831 [] [17, 3, 5] (by decide +kernel) (by decide +kernel)
private def row50647 : Row := makeRow 50647 51862527 [101293] [0, 3, 5, 3, 7, 3, 5, 3, 47] (by decide +kernel) (by decide +kernel)
private def row2178451201 : Row := makeRow 2178451201 8713804803 [] [29399] (by decide +kernel) (by decide +kernel)
private def row3455409313 : Row := makeRow 3455409313 13821637251 [] [5] (by decide +kernel) (by decide +kernel)
private def row18837062623 : Row := makeRow 18837062623 150696500983 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row410685740041 : Row := makeRow 410685740041 26283887362623 [] [19, 3, 13, 3, 6779] (by decide +kernel) (by decide +kernel)
private def row136364134561 : Row := makeRow 136364134561 34909218447615 [] [7, 3, 13, 3, 145177, 3, 7] (by decide +kernel) (by decide +kernel)
private def row166484865277 : Row := makeRow 166484865277 42620125510911 [] [61, 3, 5, 3, 29, 3, 5] (by decide +kernel) (by decide +kernel)
private def row129457969987 : Row := makeRow 129457969987 8285310079167 [] [383, 3, 5, 3, 83] (by decide +kernel) (by decide +kernel)
private def row4518056138387 : Row := makeRow 4518056138387 2313244742854143 [18072224553547] [3, 0, 3, 283, 3, 7, 3, 61] (by decide +kernel) (by decide +kernel)
private def row1815618775091 : Row := makeRow 1815618775091 1859193625693183 [] [3, 7, 3, 5, 3, 383, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row487939691773951 : Row := makeRow 487939691773951 1951758767095803 [] [7] (by decide +kernel) (by decide +kernel)
private def row8545403801 : Row := makeRow 8545403801 68363230407 [] [3, 24709] (by decide +kernel) (by decide +kernel)
private def row11717437957 : Row := makeRow 11717437957 187479007311 [23434875913] [0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row57679172569 : Row := makeRow 57679172569 922866761103 [] [7, 3, 11] (by decide +kernel) (by decide +kernel)
private def row215717353 : Row := makeRow 215717353 1725738823 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row183106187 : Row := makeRow 183106187 5859397983 [] [3, 443, 3, 23] (by decide +kernel) (by decide +kernel)
private def row46869774677 : Row := makeRow 46869774677 374958197415 [] [3, 404197] (by decide +kernel) (by decide +kernel)
private def row1476212671 : Row := makeRow 1476212671 5904850683 [] [293] (by decide +kernel) (by decide +kernel)
private def row8091170797 : Row := makeRow 8091170797 129458732751 [] [11, 3, 5] (by decide +kernel) (by decide +kernel)
private def row761 : Row := makeRow 761 12175 [] [3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row13481563 : Row := makeRow 13481563 53926251 [] [5] (by decide +kernel) (by decide +kernel)
private def row676731871 : Row := makeRow 676731871 5413854967 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row3999 : Row := makeRow 3999 255935 [31991] [11, 5, 0, 109, 7] (by decide +kernel) (by decide +kernel)
private def row15366773 : Row := makeRow 15366773 245868367 [] [3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row6653777 : Row := makeRow 6653777 212920863 [26615107] [3, 0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row5636053 : Row := makeRow 5636053 180353695 [] [5, 3, 1213, 3] (by decide +kernel) (by decide +kernel)
private def row106460419 : Row := makeRow 106460419 851683351 [212920837] [0, 3] (by decide +kernel) (by decide +kernel)
private def row31991 : Row := makeRow 31991 255927 [] [3, 11] (by decide +kernel) (by decide +kernel)
private def row4841 : Row := makeRow 4841 19363 [] [3] (by decide +kernel) (by decide +kernel)
private def row1209 : Row := makeRow 1209 309503 [2417] [0, 5, 19, 23, 11, 5, 17] (by decide +kernel) (by decide +kernel)
private def row12599664433 : Row := makeRow 12599664433 201594630927 [] [5, 3, 13] (by decide +kernel) (by decide +kernel)
private def row196845361 : Row := makeRow 196845361 201569649663 [100784824831] [409, 3, 17, 3, 13, 3, 2339, 3, 0] (by decide +kernel) (by decide +kernel)
private def row124101247 : Row := makeRow 124101247 3971239903 [] [7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row12302131 : Row := makeRow 12302131 196834095 [] [11, 3, 2731] (by decide +kernel) (by decide +kernel)
private def row580749913 : Row := makeRow 580749913 9291998607 [] [5, 3, 11] (by decide +kernel) (by decide +kernel)
private def row2953807 : Row := makeRow 2953807 23630455 [] [19, 3] (by decide +kernel) (by decide +kernel)
private def row48395130367 : Row := makeRow 48395130367 387161042935 [] [17, 3] (by decide +kernel) (by decide +kernel)
private def row381222241 : Row := makeRow 381222241 3049777927 [] [29, 3] (by decide +kernel) (by decide +kernel)
private def row9370493 : Row := makeRow 9370493 37481971 [] [3] (by decide +kernel) (by decide +kernel)
private def row70897 : Row := makeRow 70897 283587 [141793] [0] (by decide +kernel) (by decide +kernel)
private def row7942478581 : Row := makeRow 7942478581 31769914323 [] [71] (by decide +kernel) (by decide +kernel)
private def row12883 : Row := makeRow 12883 412255 [] [5, 3, 23, 3] (by decide +kernel) (by decide +kernel)
private def row1717879 : Row := makeRow 1717879 13743031 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row5966321 : Row := makeRow 5966321 23865283 [] [3] (by decide +kernel) (by decide +kernel)
private def row55890103 : Row := makeRow 55890103 894241647 [] [5, 3, 47] (by decide +kernel) (by decide +kernel)
private def row499423 : Row := makeRow 499423 31963071 [] [5, 3, 7, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1527881983 : Row := makeRow 1527881983 6111527931 [] [5] (by decide +kernel) (by decide +kernel)
private def row19155235657 : Row := makeRow 19155235657 4903740328191 [] [71, 3, 5, 3, 67, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2575059583 : Row := makeRow 2575059583 5273722025983 [] [5, 3, 13, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row9576510331 : Row := makeRow 9576510331 612896661183 [] [19, 3, 7487, 3, 13] (by decide +kernel) (by decide +kernel)
private def row9109443241 : Row := makeRow 9109443241 583004367423 [72875545927] [523, 3, 0, 3, 419] (by decide +kernel) (by decide +kernel)
private def row72875545927 : Row := makeRow 72875545927 583004367415 [] [53, 3] (by decide +kernel) (by decide +kernel)
private def row1461 : Row := makeRow 1461 5843 [] [23] (by decide +kernel) (by decide +kernel)
private def row3419 : Row := makeRow 3419 27351 [] [3, 5] (by decide +kernel) (by decide +kernel)
private def row8538431 : Row := makeRow 8538431 34153723 [] [3] (by decide +kernel) (by decide +kernel)
private def row16121887 : Row := makeRow 16121887 64487547 [32243773] [0] (by decide +kernel) (by decide +kernel)
private def row580093 : Row := makeRow 580093 2320371 [] [5] (by decide +kernel) (by decide +kernel)
private def row13500313 : Row := makeRow 13500313 54001251 [] [5] (by decide +kernel) (by decide +kernel)
private def row44340031 : Row := makeRow 44340031 354720247 [] [43, 3] (by decide +kernel) (by decide +kernel)
private def row17209291 : Row := makeRow 17209291 68837163 [34418581] [0] (by decide +kernel) (by decide +kernel)
private def row100138817 : Row := makeRow 100138817 801110535 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row886306273 : Row := makeRow 886306273 7090450183 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row86625947587 : Row := makeRow 86625947587 5544060645567 [] [7, 3, 5, 3, 31] (by decide +kernel) (by decide +kernel)
private def row35184094183423 : Row := makeRow 35184094183423 140736376733691 [] [5] (by decide +kernel) (by decide +kernel)
private def row178003572659 : Row := makeRow 178003572659 2916410534445055 [] [3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 47, 3] (by decide +kernel) (by decide +kernel)
private def row289157867896831 : Row := makeRow 289157867896831 2313262943174647 [578315735793661] [0, 3] (by decide +kernel) (by decide +kernel)
private def row374744181437813 : Row := makeRow 374744181437813 2997953451502503 [] [3, 54833] (by decide +kernel) (by decide +kernel)
private def row23434775573 : Row := makeRow 23434775573 93739102291 [] [3] (by decide +kernel) (by decide +kernel)
private def row51341853049 : Row := makeRow 51341853049 205367412195 [] [7] (by decide +kernel) (by decide +kernel)
private def row6367605121 : Row := makeRow 6367605121 203763363871 [] [13, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row147082048289 : Row := makeRow 147082048289 588328193155 [] [3] (by decide +kernel) (by decide +kernel)
private def row45750856481 : Row := makeRow 45750856481 732013703695 [183003425923] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row94477205503 : Row := makeRow 94477205503 1511635288047 [] [5, 3, 13] (by decide +kernel) (by decide +kernel)
private def row91501887487 : Row := makeRow 91501887487 732015099895 [] [19259, 3] (by decide +kernel) (by decide +kernel)
private def row23434875913 : Row := makeRow 23434875913 187479007303 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row57712853 : Row := makeRow 57712853 461702823 [] [3, 7] (by decide +kernel) (by decide +kernel)
private def row2354649077 : Row := makeRow 2354649077 37674385231 [] [3, 29, 3] (by decide +kernel) (by decide +kernel)
private def row28369349887 : Row := makeRow 28369349887 226954799095 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row35297951743 : Row := makeRow 35297951743 282383613943 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row441843891487 : Row := makeRow 441843891487 113112036220671 [883687782973] [0, 3, 5, 3, 13, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1604440111 : Row := makeRow 1604440111 25671041775 [3208880221] [0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row16841 : Row := makeRow 16841 269455 [] [3, 31, 3] (by decide +kernel) (by decide +kernel)
private def row125857 : Row := makeRow 125857 503427 [] [7] (by decide +kernel) (by decide +kernel)
private def row264970133 : Row := makeRow 264970133 4239522127 [1059880531] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row1039603783 : Row := makeRow 1039603783 4158415131 [] [5] (by decide +kernel) (by decide +kernel)
private def row34471673 : Row := makeRow 34471673 551546767 [137886691] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row133520323 : Row := makeRow 133520323 1068162583 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row173830567 : Row := makeRow 173830567 695322267 [] [4483] (by decide +kernel) (by decide +kernel)
private def row50349 : Row := makeRow 50349 402791 [] [101, 5] (by decide +kernel) (by decide +kernel)
private def row212920837 : Row := makeRow 212920837 1703366695 [425841673] [0, 3] (by decide +kernel) (by decide +kernel)
private def row5773309 : Row := makeRow 5773309 2955934207 [11546617] [0, 3, 37, 3, 2143, 3, 4787, 3] (by decide +kernel) (by decide +kernel)
private def row257 : Row := makeRow 257 2055 [] [3, 13] (by decide +kernel) (by decide +kernel)
private def row38374885177 : Row := makeRow 38374885177 306999081415 [76749770353] [0, 3] (by decide +kernel) (by decide +kernel)
private def row196870111 : Row := makeRow 196870111 6299843551 [] [7, 3, 7607, 3] (by decide +kernel) (by decide +kernel)
private def row1512175297 : Row := makeRow 1512175297 6048701187 [] [11] (by decide +kernel) (by decide +kernel)
private def row149902531 : Row := makeRow 149902531 9593761983 [] [31, 3, 6361, 3, 7] (by decide +kernel) (by decide +kernel)
private def row51571 : Row := makeRow 51571 412567 [103141] [0, 3] (by decide +kernel) (by decide +kernel)
private def row51553 : Row := makeRow 51553 206211 [] [5] (by decide +kernel) (by decide +kernel)
private def row4159689091 : Row := makeRow 4159689091 16638756363 [] [101] (by decide +kernel) (by decide +kernel)
private def row2398086451 : Row := makeRow 2398086451 19184691607 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row12599687167 : Row := makeRow 12599687167 50398748667 [] [7] (by decide +kernel) (by decide +kernel)
private def row737161 : Row := makeRow 737161 2948643 [1474321] [0] (by decide +kernel) (by decide +kernel)
private def row255658267 : Row := makeRow 255658267 1022633067 [] [7] (by decide +kernel) (by decide +kernel)
private def row171413 : Row := makeRow 171413 685651 [] [3] (by decide +kernel) (by decide +kernel)
private def row21659344543 : Row := makeRow 21659344543 173274756343 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row43318429597 : Row := makeRow 43318429597 693094873551 [] [419, 3, 5] (by decide +kernel) (by decide +kernel)
private def row2707088863 : Row := makeRow 2707088863 21656710903 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1713 : Row := makeRow 1713 6851 [] [5] (by decide +kernel) (by decide +kernel)
private def row137688703 : Row := makeRow 137688703 1101509623 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row2063600521 : Row := makeRow 2063600521 8254402083 [] [73939] (by decide +kernel) (by decide +kernel)
private def row259979263 : Row := makeRow 259979263 2079834103 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row27697483 : Row := makeRow 27697483 221579863 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1861353463 : Row := makeRow 1861353463 238253243263 [] [5, 3, 151, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row33017011243 : Row := makeRow 33017011243 264136089943 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row515893753 : Row := makeRow 515893753 8254300047 [] [5, 3, 653] (by decide +kernel) (by decide +kernel)
private def row443159537 : Row := makeRow 443159537 7090552591 [] [3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row533527 : Row := makeRow 533527 2134107 [] [13] (by decide +kernel) (by decide +kernel)
private def row33671 : Row := makeRow 33671 134683 [] [3] (by decide +kernel) (by decide +kernel)
private def row9418531327 : Row := makeRow 9418531327 4822288039423 [] [17, 3, 5, 3, 7, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row687681339391 : Row := makeRow 687681339391 11002901430255 [5501450715127] [7, 3, 0] (by decide +kernel) (by decide +kernel)
private def row8517926610019 : Row := makeRow 8517926610019 34071706440075 [17035853220037] [0] (by decide +kernel) (by decide +kernel)
private def row266185206811 : Row := makeRow 266185206811 68143412943615 [] [23609, 3, 11, 3, 47, 3, 233] (by decide +kernel) (by decide +kernel)
private def row1464856481 : Row := makeRow 1464856481 46875407391 [] [3, 13, 3, 5] (by decide +kernel) (by decide +kernel)
private def row1093810609331 : Row := makeRow 1093810609331 1120062063954943 [] [3, 2953, 3, 5, 3, 23, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row2281671182262271 : Row := makeRow 2281671182262271 18253369458098167 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row578315735793661 : Row := makeRow 578315735793661 4626525886349287 [] [19, 3] (by decide +kernel) (by decide +kernel)
private def row11717387791 : Row := makeRow 11717387791 93739102327 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row177318289 : Row := makeRow 177318289 709273155 [] [19] (by decide +kernel) (by decide +kernel)
private def row20810406181 : Row := makeRow 20810406181 166483249447 [] [911, 3] (by decide +kernel) (by decide +kernel)
private def row2022799477 : Row := makeRow 2022799477 8091197907 [] [11] (by decide +kernel) (by decide +kernel)
private def row1186585763 : Row := makeRow 1186585763 4746343051 [] [3] (by decide +kernel) (by decide +kernel)
private def row12834039727 : Row := makeRow 12834039727 102672317815 [] [31, 3] (by decide +kernel) (by decide +kernel)
private def row34181425651 : Row := makeRow 34181425651 273451405207 [68362851301] [0, 3] (by decide +kernel) (by decide +kernel)
private def row17271781687 : Row := makeRow 17271781687 69087126747 [] [11] (by decide +kernel) (by decide +kernel)
private def row3812028841471 : Row := makeRow 3812028841471 121984922927071 [] [7, 3, 232153, 3] (by decide +kernel) (by decide +kernel)
private def row6363959912473 : Row := makeRow 6363959912473 101823358599567 [] [5, 3, 89] (by decide +kernel) (by decide +kernel)
private def row137422045183 : Row := makeRow 137422045183 549688180731 [] [5] (by decide +kernel) (by decide +kernel)
private def row1523 : Row := makeRow 1523 6091 [] [3] (by decide +kernel) (by decide +kernel)
private def row8153 : Row := makeRow 8153 65223 [32611] [3, 0] (by decide +kernel) (by decide +kernel)
private def row43120691 : Row := makeRow 43120691 1379862111 [] [3, 1051, 3, 5] (by decide +kernel) (by decide +kernel)
private def row547141781 : Row := makeRow 547141781 4377134247 [2188567123] [3, 0] (by decide +kernel) (by decide +kernel)
private def row51987 : Row := makeRow 51987 207947 [] [173] (by decide +kernel) (by decide +kernel)
private def row95231 : Row := makeRow 95231 380923 [] [3] (by decide +kernel) (by decide +kernel)
private def row223 : Row := makeRow 223 891 [] [5] (by decide +kernel) (by decide +kernel)
private def row21659343253 : Row := makeRow 21659343253 173274746023 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row9291427441 : Row := makeRow 9291427441 297325678111 [] [67, 3, 23, 3] (by decide +kernel) (by decide +kernel)
private def row189011437 : Row := makeRow 189011437 96773855743 [] [157, 3, 5, 3, 11, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row76749770353 : Row := makeRow 76749770353 306999081411 [] [5] (by decide +kernel) (by decide +kernel)
private def row50398371601 : Row := makeRow 50398371601 201593486403 [] [7] (by decide +kernel) (by decide +kernel)
private def row7942479871 : Row := makeRow 7942479871 508318711743 [] [7, 3, 11, 3, 23] (by decide +kernel) (by decide +kernel)
private def row13744051 : Row := makeRow 13744051 54976203 [] [2441] (by decide +kernel) (by decide +kernel)
private def row1039587403 : Row := makeRow 1039587403 8316699223 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row1199430721 : Row := makeRow 1199430721 9595445767 [] [37, 3] (by decide +kernel) (by decide +kernel)
private def row27917287411 : Row := makeRow 27917287411 223338299287 [] [67, 3] (by decide +kernel) (by decide +kernel)
private def row27917207539 : Row := makeRow 27917207539 223337660311 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row27259609 : Row := makeRow 27259609 109038435 [] [29] (by decide +kernel) (by decide +kernel)
private def row47653531 : Row := makeRow 47653531 190614123 [] [2557] (by decide +kernel) (by decide +kernel)
private def row9592297777 : Row := makeRow 9592297777 38369191107 [] [53] (by decide +kernel) (by decide +kernel)
private def row11712634939 : Row := makeRow 11712634939 46850539755 [] [31] (by decide +kernel) (by decide +kernel)
private def row78161 : Row := makeRow 78161 312643 [] [3] (by decide +kernel) (by decide +kernel)
private def row5827 : Row := makeRow 5827 93231 [] [43, 3, 5] (by decide +kernel) (by decide +kernel)
private def row6160337 : Row := makeRow 6160337 24641347 [] [3] (by decide +kernel) (by decide +kernel)
private def row21461 : Row := makeRow 21461 85843 [] [3] (by decide +kernel) (by decide +kernel)
private def row7977547 : Row := makeRow 7977547 31910187 [] [7] (by decide +kernel) (by decide +kernel)
private def row346550171647 : Row := makeRow 346550171647 11089605492703 [] [17, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row261438842689 : Row := makeRow 261438842689 4183021483023 [] [29, 3, 317] (by decide +kernel) (by decide +kernel)
private def row65359324993 : Row := makeRow 65359324993 4182996799551 [] [5, 3, 41, 3, 5] (by decide +kernel) (by decide +kernel)
private def row916952171497 : Row := makeRow 916952171497 7335617371975 [] [4969, 3] (by decide +kernel) (by decide +kernel)
private def row76621394761 : Row := makeRow 76621394761 4903769264703 [] [31, 3, 89, 3, 7] (by decide +kernel) (by decide +kernel)
private def row583004659711 : Row := makeRow 583004659711 9328074555375 [] [1327, 3, 79] (by decide +kernel) (by decide +kernel)
private def row763940609 : Row := makeRow 763940609 3055762435 [] [3] (by decide +kernel) (by decide +kernel)
private def row857 : Row := makeRow 857 3427 [] [3] (by decide +kernel) (by decide +kernel)
private def row35123 : Row := makeRow 35123 140491 [] [3] (by decide +kernel) (by decide +kernel)
private def row1092907009 : Row := makeRow 1092907009 4371628035 [] [19] (by decide +kernel) (by decide +kernel)
private def row272327413 : Row := makeRow 272327413 1089309651 [] [5] (by decide +kernel) (by decide +kernel)
private def row107981953 : Row := makeRow 107981953 1727711247 [] [5, 3, 181] (by decide +kernel) (by decide +kernel)
private def row801105761 : Row := makeRow 801105761 6408846087 [] [3, 23] (by decide +kernel) (by decide +kernel)
private def row529309663 : Row := makeRow 529309663 4234477303 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row253951 : Row := makeRow 253951 1015803 [507901] [0] (by decide +kernel) (by decide +kernel)
private def row260461 : Row := makeRow 260461 1041843 [520921] [0] (by decide +kernel) (by decide +kernel)
private def row25513 : Row := makeRow 25513 102051 [] [5] (by decide +kernel) (by decide +kernel)
private def row269291 : Row := makeRow 269291 1077163 [] [3] (by decide +kernel) (by decide +kernel)
private def row37965992017 : Row := makeRow 37965992017 303727936135 [] [29, 3] (by decide +kernel) (by decide +kernel)
private def row66026856991 : Row := makeRow 66026856991 528214855927 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row528147939511 : Row := makeRow 528147939511 8450367032175 [] [107, 3, 389] (by decide +kernel) (by decide +kernel)
private def row789289606711 : Row := makeRow 789289606711 6314316853687 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row5544725434249 : Row := makeRow 5544725434249 44357803473991 [] [960667, 3] (by decide +kernel) (by decide +kernel)
private def row4045560223 : Row := makeRow 4045560223 16182240891 [] [5] (by decide +kernel) (by decide +kernel)
private def row2927688917483 : Row := makeRow 2927688917483 1498976725751295 [46843022679727] [3, 23, 3, 0, 3, 7, 3, 17] (by decide +kernel) (by decide +kernel)
private def row282345182867 : Row := makeRow 282345182867 1156485869023231 [1129380731467, 4517522925871] [3, 0, 3, 0, 3, 37, 3, 181, 3, 19, 3] (by decide +kernel) (by decide +kernel)
private def row7182624164825089 : Row := makeRow 7182624164825089 57460993318600711 [] [17, 3] (by decide +kernel) (by decide +kernel)
private def row14419948961 : Row := makeRow 14419948961 57679795843 [] [3] (by decide +kernel) (by decide +kernel)
private def row45745097123 : Row := makeRow 45745097123 731921553967 [182980388491] [3, 0, 3] (by decide +kernel) (by decide +kernel)
private def row366006851837 : Row := makeRow 366006851837 1464027407347 [] [3] (by decide +kernel) (by decide +kernel)
private def row1418547317 : Row := makeRow 1418547317 5674189267 [] [3] (by decide +kernel) (by decide +kernel)
private def row21490171777 : Row := makeRow 21490171777 171921374215 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row923404681 : Row := makeRow 923404681 29548949791 [] [211, 3, 397, 3] (by decide +kernel) (by decide +kernel)
private def row14073857171 : Row := makeRow 14073857171 112590857367 [] [3, 13] (by decide +kernel) (by decide +kernel)
private def row94477656053 : Row := makeRow 94477656053 377910624211 [] [3] (by decide +kernel) (by decide +kernel)
private def row1064730364729 : Row := makeRow 1064730364729 17035685835663 [] [139, 3, 13] (by decide +kernel) (by decide +kernel)
private def row3507142786249 : Row := makeRow 3507142786249 14028571144995 [] [7] (by decide +kernel) (by decide +kernel)
private def row1767379041481 : Row := makeRow 1767379041481 14139032331847 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row441841382161 : Row := makeRow 441841382161 14138924229151 [] [7, 3, 17, 3] (by decide +kernel) (by decide +kernel)
private def row3208880221 : Row := makeRow 3208880221 51342083535 [6417760441] [0, 3, 7] (by decide +kernel) (by decide +kernel)
private def row6417760441 : Row := makeRow 6417760441 51342083527 [] [2309, 3] (by decide +kernel) (by decide +kernel)
private def row17043546271 : Row := makeRow 17043546271 136348370167 [] [41, 3] (by decide +kernel) (by decide +kernel)
private def row617 : Row := makeRow 617 4935 [2467] [3, 0] (by decide +kernel) (by decide +kernel)
private def row743 : Row := makeRow 743 5943 [2971] [3, 0] (by decide +kernel) (by decide +kernel)
private def row1059880531 : Row := makeRow 1059880531 4239522123 [] [11] (by decide +kernel) (by decide +kernel)
private def row134936611 : Row := makeRow 134936611 539746443 [269873221] [0] (by decide +kernel) (by decide +kernel)
private def row425841673 : Row := makeRow 425841673 1703366691 [] [5] (by decide +kernel) (by decide +kernel)
private def row39613183 : Row := makeRow 39613183 158452731 [] [5] (by decide +kernel) (by decide +kernel)
private def row26615107 : Row := makeRow 26615107 212920855 [] [17, 3] (by decide +kernel) (by decide +kernel)
private def row23093407 : Row := makeRow 23093407 184747255 [] [5647, 3] (by decide +kernel) (by decide +kernel)
private def row4429 : Row := makeRow 4429 17715 [] [17] (by decide +kernel) (by decide +kernel)
private def row301 : Row := makeRow 301 1203 [601] [0] (by decide +kernel) (by decide +kernel)
private def row496404991 : Row := makeRow 496404991 1985619963 [] [1319] (by decide +kernel) (by decide +kernel)
private def row2147074051 : Row := makeRow 2147074051 8588296203 [4294148101] [0] (by decide +kernel) (by decide +kernel)
private def row103141 : Row := makeRow 103141 412563 [206281] [0] (by decide +kernel) (by decide +kernel)
private def row5117771671 : Row := makeRow 5117771671 81884346735 [10235543341] [0, 3, 389] (by decide +kernel) (by decide +kernel)
private def row10235543341 : Row := makeRow 10235543341 81884346727 [] [23, 3] (by decide +kernel) (by decide +kernel)
private def row159930367 : Row := makeRow 159930367 1279442935 [] [151, 3] (by decide +kernel) (by decide +kernel)
private def row87197 : Row := makeRow 87197 348787 [] [3] (by decide +kernel) (by decide +kernel)
private def row141577 : Row := makeRow 141577 566307 [] [13] (by decide +kernel) (by decide +kernel)
private def row1717567 : Row := makeRow 1717567 6870267 [] [13] (by decide +kernel) (by decide +kernel)
private def row173551711 : Row := makeRow 173551711 694206843 [] [7] (by decide +kernel) (by decide +kernel)
private def row17175463 : Row := makeRow 17175463 1099229631 [137403703] [5, 3, 0, 3, 5] (by decide +kernel) (by decide +kernel)
private def row137403703 : Row := makeRow 137403703 1099229623 [] [5, 3] (by decide +kernel) (by decide +kernel)
private def row10846981 : Row := makeRow 10846981 43387923 [] [41] (by decide +kernel) (by decide +kernel)
private def row85711 : Row := makeRow 85711 342843 [] [37] (by decide +kernel) (by decide +kernel)
private def row3212444671 : Row := makeRow 3212444671 12849778683 [] [13] (by decide +kernel) (by decide +kernel)
private def row772800114217 : Row := makeRow 772800114217 3091200456867 [] [53] (by decide +kernel) (by decide +kernel)
private def row145751164927 : Row := makeRow 145751164927 74624596442623 [] [7, 3, 5, 3, 841889, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row274842181897 : Row := makeRow 274842181897 4397474910351 [] [5669, 3, 5] (by decide +kernel) (by decide +kernel)
private def row205596450817 : Row := makeRow 205596450817 6579086426143 [] [283, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row153241880689 : Row := makeRow 153241880689 4903740182047 [] [19, 3, 11, 3] (by decide +kernel) (by decide +kernel)
private def row32404470517 : Row := makeRow 32404470517 1036943056543 [] [17, 3, 5, 3] (by decide +kernel) (by decide +kernel)
private def row36437791231 : Row := makeRow 36437791231 291502329847 [] [11, 3] (by decide +kernel) (by decide +kernel)
private def row27983129 : Row := makeRow 27983129 111932515 [] [3] (by decide +kernel) (by decide +kernel)
private def row3421 : Row := makeRow 3421 13683 [6841] [0] (by decide +kernel) (by decide +kernel)
private def row810367 : Row := makeRow 810367 3241467 [1620733] [0] (by decide +kernel) (by decide +kernel)
private def row1356841 : Row := makeRow 1356841 5427363 [] [359] (by decide +kernel) (by decide +kernel)
private def row8609791 : Row := makeRow 8609791 34439163 [] [1847] (by decide +kernel) (by decide +kernel)
private def row757697 : Row := makeRow 757697 3030787 [] [3] (by decide +kernel) (by decide +kernel)
private def row4269221 : Row := makeRow 4269221 17076883 [] [3] (by decide +kernel) (by decide +kernel)
private def row6209773 : Row := makeRow 6209773 24839091 [] [5] (by decide +kernel) (by decide +kernel)
private def row136614661 : Row := makeRow 136614661 546458643 [] [17] (by decide +kernel) (by decide +kernel)
private def row32243773 : Row := makeRow 32243773 128975091 [] [5] (by decide +kernel) (by decide +kernel)
private def row66042273259 : Row := makeRow 66042273259 264169093035 [] [7] (by decide +kernel) (by decide +kernel)
private def row86795221 : Row := makeRow 86795221 694361767 [] [19, 3] (by decide +kernel) (by decide +kernel)
private def row4406050807 : Row := makeRow 4406050807 17624203227 [] [7] (by decide +kernel) (by decide +kernel)
private def row783487 : Row := makeRow 783487 3133947 [] [373] (by decide +kernel) (by decide +kernel)
private def row68182084489 : Row := makeRow 68182084489 272728337955 [] [569] (by decide +kernel) (by decide +kernel)
private def row549686607871 : Row := makeRow 549686607871 8794985725935 [] [23, 3, 41] (by decide +kernel) (by decide +kernel)
private def row274842517603 : Row := makeRow 274842517603 4397480281647 [] [5, 3, 24169] (by decide +kernel) (by decide +kernel)
private def row5501450715127 : Row := makeRow 5501450715127 22005802860507 [] [449] (by decide +kernel) (by decide +kernel)
private def row171920334847 : Row := makeRow 171920334847 22005802860415 [] [29, 3, 5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row8794951649443 : Row := makeRow 8794951649443 35179806597771 [] [5] (by decide +kernel) (by decide +kernel)
private def row17035987771651 : Row := makeRow 17035987771651 68143951086603 [] [37] (by decide +kernel) (by decide +kernel)
private def row16900734056419 : Row := makeRow 16900734056419 67602936225675 [] [157] (by decide +kernel) (by decide +kernel)
private def row33013432567 : Row := makeRow 33013432567 132053730267 [] [67] (by decide +kernel) (by decide +kernel)
private def row3338459019480007 : Row := makeRow 3338459019480007 13353836077920027 [] [13] (by decide +kernel) (by decide +kernel)
private def row3619579773739009 : Row := makeRow 3619579773739009 14478319094956035 [] [168559] (by decide +kernel) (by decide +kernel)
private def row183003425923 : Row := makeRow 183003425923 732013703691 [] [5] (by decide +kernel) (by decide +kernel)
private def row883576068163 : Row := makeRow 883576068163 3534304272651 [] [5] (by decide +kernel) (by decide +kernel)
private def row8522760703 : Row := makeRow 8522760703 34091042811 [] [5] (by decide +kernel) (by decide +kernel)
private def row7387245301 : Row := makeRow 7387245301 29548981203 [] [13] (by decide +kernel) (by decide +kernel)
private def row54799001527 : Row := makeRow 54799001527 219196006107 [] [7] (by decide +kernel) (by decide +kernel)
private def row54792103141 : Row := makeRow 54792103141 219168412563 [] [11] (by decide +kernel) (by decide +kernel)
private def row476505055681 : Row := makeRow 476505055681 1906020222723 [] [7] (by decide +kernel) (by decide +kernel)
private def row68362851301 : Row := makeRow 68362851301 273451405203 [] [20431] (by decide +kernel) (by decide +kernel)
private def row34071178172641 : Row := makeRow 34071178172641 136284712690563 [] [23] (by decide +kernel) (by decide +kernel)
private def row15248115365887 : Row := makeRow 15248115365887 60992461463547 [] [41] (by decide +kernel) (by decide +kernel)
private def row21659089537 : Row := makeRow 21659089537 86636358147 [] [13] (by decide +kernel) (by decide +kernel)
private def row2929363201 : Row := makeRow 2929363201 11717452803 [] [11] (by decide +kernel) (by decide +kernel)
private def row2188885259 : Row := makeRow 2188885259 8755541035 [] [3] (by decide +kernel) (by decide +kernel)
private def row25470664831 : Row := makeRow 25470664831 101882659323 [] [617] (by decide +kernel) (by decide +kernel)
private def row42974933227 : Row := makeRow 42974933227 171899732907 [] [11] (by decide +kernel) (by decide +kernel)
private def row2111 : Row := makeRow 2111 8443 [] [3] (by decide +kernel) (by decide +kernel)
private def row1487 : Row := makeRow 1487 5947 [] [3] (by decide +kernel) (by decide +kernel)
private def row2467 : Row := makeRow 2467 9867 [4933] [0] (by decide +kernel) (by decide +kernel)
private def row137886691 : Row := makeRow 137886691 1103093527 [] [13, 3] (by decide +kernel) (by decide +kernel)
private def row137862721 : Row := makeRow 137862721 551450883 [] [157] (by decide +kernel) (by decide +kernel)
private def row97509343 : Row := makeRow 97509343 3120298975 [] [5, 3, 7, 3] (by decide +kernel) (by decide +kernel)
private def row131028181 : Row := makeRow 131028181 1048225447 [] [7, 3] (by decide +kernel) (by decide +kernel)
private def row11546617 : Row := makeRow 11546617 46186467 [] [31] (by decide +kernel) (by decide +kernel)
private def rows1 (w : ℕ) : Row := (if w < 11 then (if w < 7 then (if w < 3 then row1 else row3) else (if w < 9 then row7 else row9)) else (if w < 21 then (if w < 13 then row11 else row13) else (if w < 31 then row21 else row31)))
private def rows33 (w : ℕ) : Row := (if w < 47 then (if w < 41 then (if w < 39 then row33 else row39) else (if w < 43 then row41 else row43)) else (if w < 71 then (if w < 61 then row47 else row61) else (if w < 77 then row71 else row77)))
private def rows83 (w : ℕ) : Row := (if w < 129 then (if w < 103 then (if w < 93 then row83 else row93) else (if w < 127 then row103 else row127)) else (if w < 141 then (if w < 131 then row129 else row131) else (if w < 143 then row141 else row143)))
private def rows163 (w : ℕ) : Row := (if w < 257 then (if w < 191 then (if w < 183 then row163 else row183) else (if w < 223 then row191 else row223)) else (if w < 301 then (if w < 263 then row257 else row263) else (if w < 309 then row301 else row309)))
private def rows311 (w : ℕ) : Row := (if w < 403 then (if w < 381 then (if w < 341 then row311 else row341) else (if w < 383 then row381 else row383)) else (if w < 487 then (if w < 429 then row403 else row429) else (if w < 517 then row487 else row517)))
private def rows523 (w : ℕ) : Row := (if w < 617 then (if w < 571 then (if w < 559 then row523 else row559) else (if w < 611 then row571 else row611)) else (if w < 743 then (if w < 671 then row617 else row671) else (if w < 751 then row743 else row751)))
private def rows761 (w : ℕ) : Row := (if w < 991 then (if w < 823 then (if w < 793 then row761 else row793) else (if w < 857 then row823 else row857)) else (if w < 1033 then (if w < 1023 then row991 else row1023) else (if w < 1051 then row1033 else row1051)))
private def rows1117 (w : ℕ) : Row := (if w < 1333 then (if w < 1209 then (if w < 1133 then row1117 else row1133) else (if w < 1291 then row1209 else row1291)) else (if w < 1457 then (if w < 1397 then row1333 else row1397) else (if w < 1461 then row1457 else row1461)))
private def rows1487 (w : ℕ) : Row := (if w < 1663 then (if w < 1531 then (if w < 1523 then row1487 else row1523) else (if w < 1651 then row1531 else row1651)) else (if w < 1713 then (if w < 1677 then row1663 else row1677) else (if w < 1951 then row1713 else row1951)))
private def rows2021 (w : ℕ) : Row := (if w < 2467 then (if w < 2111 then (if w < 2101 then row2021 else row2101) else (if w < 2287 then row2111 else row2287)) else (if w < 2683 then (if w < 2483 then row2467 else row2483) else (if w < 3061 then row2683 else row3061)))
private def rows3193 (w : ℕ) : Row := (if w < 3873 then (if w < 3419 then (if w < 3301 then row3193 else row3301) else (if w < 3421 then row3419 else row3421)) else (if w < 3967 then (if w < 3937 then row3873 else row3937) else (if w < 3999 then row3967 else row3999)))
private def rows4201 (w : ℕ) : Row := (if w < 4567 then (if w < 4429 then (if w < 4213 then row4201 else row4213) else (if w < 4433 then row4429 else row4433)) else (if w < 5357 then (if w < 4841 then row4567 else row4841) else (if w < 5461 then row5357 else row5461)))
private def rows5503 (w : ℕ) : Row := (if w < 6121 then (if w < 5921 then (if w < 5827 then row5503 else row5827) else (if w < 6007 then row5921 else row6007)) else (if w < 6721 then (if w < 6331 then row6121 else row6331) else (if w < 7873 then row6721 else row7873)))
private def rows7927 (w : ℕ) : Row := (if w < 8261 then (if w < 8153 then (if w < 7933 then row7927 else row7933) else (if w < 8191 then row8153 else row8191)) else (if w < 9053 then (if w < 8263 then row8261 else row8263) else (if w < 9133 then row9053 else row9133)))
private def rows9151 (w : ℕ) : Row := (if w < 12241 then (if w < 10901 then (if w < 9763 then row9151 else row9763) else (if w < 11903 then row10901 else row11903)) else (if w < 13081 then (if w < 12883 then row12241 else row12883) else (if w < 13183 then row13081 else row13183)))
private def rows13429 (w : ℕ) : Row := (if w < 15607 then (if w < 14201 then (if w < 13663 then row13429 else row13663) else (if w < 15583 then row14201 else row15583)) else (if w < 16783 then (if w < 16381 then row15607 else row16381) else (if w < 16831 then row16783 else row16831)))
private def rows16841 (w : ℕ) : Row := (if w < 18293 then (if w < 17701 then (if w < 17329 then row16841 else row17329) else (if w < 18127 then row17701 else row18127)) else (if w < 19673 then (if w < 18301 then row18293 else row18301) else (if w < 21461 then row19673 else row21461)))
private def rows23281 (w : ℕ) : Row := (if w < 25513 then (if w < 24257 then (if w < 23311 then row23281 else row23311) else (if w < 24481 then row24257 else row24481)) else (if w < 26837 then (if w < 26161 then row25513 else row26161) else (if w < 30983 then row26837 else row30983)))
private def rows31991 (w : ℕ) : Row := (if w < 35123 then (if w < 33401 then (if w < 33023 then row31991 else row33023) else (if w < 33671 then row33401 else row33671)) else (if w < 36607 then (if w < 35401 then row35123 else row35401) else (if w < 40021 then row36607 else row40021)))
private def rows43307 (w : ℕ) : Row := (if w < 50647 then (if w < 48991 then (if w < 43637 then row43307 else row43637) else (if w < 50349 then row48991 else row50349)) else (if w < 51571 then (if w < 51553 then row50647 else row51553) else (if w < 51987 then row51571 else row51987)))
private def rows52321 (w : ℕ) : Row := (if w < 62983 then (if w < 60677 then (if w < 55513 then row52321 else row55513) else (if w < 61967 then row60677 else row61967)) else (if w < 63487 then (if w < 63463 then row62983 else row63463) else (if w < 65131 then row63487 else row65131)))
private def rows66047 (w : ℕ) : Row := (if w < 67331 then (if w < 66103 then (if w < 66077 then row66047 else row66077) else (if w < 67231 then row66103 else row67231)) else (if w < 71551 then (if w < 70897 then row67331 else row70897) else (if w < 73063 then row71551 else row73063)))
private def rows78091 (w : ℕ) : Row := (if w < 86603 then (if w < 78691 then (if w < 78161 then row78091 else row78161) else (if w < 85711 then row78691 else row85711)) else (if w < 87263 then (if w < 87197 then row86603 else row87197) else (if w < 90101 then row87263 else row90101)))
private def rows95231 (w : ℕ) : Row := (if w < 103141 then (if w < 98047 then (if w < 97927 then row95231 else row97927) else (if w < 103129 then row98047 else row103129)) else (if w < 106483 then (if w < 104521 then row103141 else row104521) else (if w < 107347 then row106483 else row107347)))
private def rows109303 (w : ℕ) : Row := (if w < 130231 then (if w < 125857 then (if w < 123931 then row109303 else row123931) else (if w < 126943 then row125857 else row126943)) else (if w < 132973 then (if w < 131071 then row130231 else row131071) else (if w < 134263 then row132973 else row134263)))
private def rows134651 (w : ℕ) : Row := (if w < 146407 then (if w < 144847 then (if w < 141577 then row134651 else row141577) else (if w < 145013 then row144847 else row145013)) else (if w < 163957 then (if w < 154739 then row146407 else row154739) else (if w < 165247 then row163957 else row165247)))
private def rows171413 (w : ℕ) : Row := (if w < 186521 then (if w < 184613 then (if w < 180191 then row171413 else row180191) else (if w < 186449 then row184613 else row186449)) else (if w < 210943 then (if w < 202591 then row186521 else row202591) else (if w < 216403 then row210943 else row216403)))
private def rows216449 (w : ℕ) : Row := (if w < 262111 then (if w < 253951 then (if w < 246581 then row216449 else row246581) else (if w < 260461 then row253951 else row260461)) else (if w < 268927 then (if w < 266827 then row262111 else row266827) else (if w < 269291 then row268927 else row269291)))
private def rows290047 (w : ℕ) : Row := (if w < 388111 then (if w < 339533 then (if w < 292351 then row290047 else row292351) else (if w < 349051 then row339533 else row349051)) else (if w < 494453 then (if w < 391711 then row388111 else row391711) else (if w < 499423 then row494453 else row499423)))
private def rows503809 (w : ℕ) : Row := (if w < 524287 then (if w < 511837 then (if w < 511829 then row503809 else row511829) else (if w < 524221 then row511837 else row524221)) else (if w < 537847 then (if w < 533527 then row524287 else row533527) else (if w < 537853 then row537847 else row537853)))
private def rows580093 (w : ℕ) : Row := (if w < 692813 then (if w < 624727 then (if w < 585727 then row580093 else row585727) else (if w < 628717 then row624727 else row628717)) else (if w < 720763 then (if w < 698093 then row692813 else row698093) else (if w < 721669 then row720763 else row721669)))
private def rows737161 (w : ℕ) : Row := (if w < 776221 then (if w < 757697 then (if w < 745951 then row737161 else row745951) else (if w < 770047 then row757697 else row770047)) else (if w < 783487 then (if w < 783421 then row776221 else row783421) else (if w < 810367 then row783487 else row810367)))
private def rows825019 (w : ℕ) : Row := (if w < 908863 then (if w < 859001 then (if w < 851863 then row825019 else row851863) else (if w < 865601 then row859001 else row865601)) else (if w < 1007491 then (if w < 969541 then row908863 else row969541) else (if w < 1015423 then row1007491 else row1015423)))
private def rows1040257 (w : ℕ) : Row := (if w < 1075693 then (if w < 1048573 then (if w < 1048447 then row1040257 else row1048447) else (if w < 1062493 then row1048573 else row1062493)) else (if w < 1149731 then (if w < 1077197 then row1075693 else row1077197) else (if w < 1169023 then row1149731 else row1169023)))
private def rows1171313 (w : ℕ) : Row := (if w < 1441781 then (if w < 1396207 then (if w < 1356841 then row1171313 else row1356841) else (if w < 1396373 then row1396207 else row1396373)) else (if w < 1554607 then (if w < 1476893 then row1441781 else row1476893) else (if w < 1564481 then row1554607 else row1564481)))
private def rows1566847 (w : ℕ) : Row := (if w < 1687243 then (if w < 1674241 then (if w < 1568767 then row1566847 else row1568767) else (if w < 1685503 then row1674241 else row1685503)) else (if w < 1717537 then (if w < 1703923 then row1687243 else row1703923) else (if w < 1717567 then row1717537 else row1717567)))
private def rows1717879 (w : ℕ) : Row := (if w < 1994623 then (if w < 1803527 then (if w < 1749161 then row1717879 else row1749161) else (if w < 1817717 then row1803527 else row1817717)) else (if w < 2080387 then (if w < 2031103 then row1994623 else row2031103) else (if w < 2086379 then row2080387 else row2086379)))
private def rows2096893 (w : ℕ) : Row := (if w < 2224129 then (if w < 2146933 then (if w < 2137537 then row2096893 else row2137537) else (if w < 2148211 then row2146933 else row2148211)) else (if w < 2517953 then (if w < 2320207 then row2224129 else row2320207) else (if w < 2712391 then row2517953 else row2712391)))
private def rows2883221 (w : ℕ) : Row := (if w < 3047167 then (if w < 2953807 then (if w < 2952517 then row2883221 else row2952517) else (if w < 2979217 then row2953807 else row2979217)) else (if w < 3109213 then (if w < 3104887 then row3047167 else row3104887) else (if w < 3137153 then row3109213 else row3137153)))
private def rows3348481 (w : ℕ) : Row := (if w < 3463183 then (if w < 3407443 then (if w < 3405823 then row3348481 else row3405823) else (if w < 3436003 then row3407443 else row3436003)) else (if w < 4269221 then (if w < 4194271 then row3463183 else row4194271) else (if w < 4302847 then row4269221 else row4302847)))
private def rows4308203 (w : ℕ) : Row := (if w < 5246623 then (if w < 4579327 then (if w < 4308821 then row4308203 else row4308821) else (if w < 5121397 then row4579327 else row5121397)) else (if w < 5636053 then (if w < 5423491 then row5246623 else row5423491) else (if w < 5722111 then row5636053 else row5722111)))
private def rows5766431 (w : ℕ) : Row := (if w < 5895997 then (if w < 5767157 then (if w < 5766463 then row5766431 else row5766463) else (if w < 5773309 then row5767157 else row5773309)) else (if w < 5968289 then (if w < 5966321 then row5895997 else row5966321) else (if w < 6152191 then row5968289 else row6152191)))
private def rows6160337 (w : ℕ) : Row := (if w < 6528859 then (if w < 6267367 then (if w < 6209773 then row6160337 else row6209773) else (if w < 6487249 then row6267367 else row6487249)) else (if w < 6741193 then (if w < 6653777 then row6528859 else row6653777) else (if w < 6814873 then row6741193 else row6814873)))
private def rows6815731 (w : ℕ) : Row := (if w < 6986263 then (if w < 6872401 then (if w < 6871997 then row6815731 else row6871997) else (if w < 6924793 then row6872401 else row6924793)) else (if w < 7270903 then (if w < 6996643 then row6986263 else row6996643) else (if w < 7755037 then row7270903 else row7755037)))
private def rows7766609 (w : ℕ) : Row := (if w < 8189263 then (if w < 8059801 then (if w < 7977547 then row7766609 else row7977547) else (if w < 8123383 then row8059801 else row8123383)) else (if w < 8538431 then (if w < 8538337 then row8189263 else row8538337) else (if w < 8605543 then row8538431 else row8605543)))
private def rows8605567 (w : ℕ) : Row := (if w < 9075209 then (if w < 8617631 then (if w < 8609791 then row8605567 else row8609791) else (if w < 9072529 then row8617631 else row9072529)) else (if w < 9355231 then (if w < 9352183 then row9075209 else row9352183) else (if w < 9370493 then row9355231 else row9370493)))
private def rows9995647 (w : ℕ) : Row := (if w < 10241503 then (if w < 10074343 then (if w < 10071811 then row9995647 else row10071811) else (if w < 10164043 then row10074343 else row10164043)) else (if w < 10846981 then (if w < 10574581 then row10241503 else row10574581) else (if w < 11082401 then row10846981 else row11082401)))
private def rows11085007 (w : ℕ) : Row := (if w < 11534303 then (if w < 11442827 then (if w < 11169653 then row11085007 else row11169653) else (if w < 11532917 then row11442827 else row11532917)) else (if w < 11687423 then (if w < 11546617 then row11534303 else row11546617) else (if w < 11815219 then row11687423 else row11815219)))
private def rows12029753 (w : ℕ) : Row := (if w < 13393927 then (if w < 12436729 then (if w < 12302131 then row12029753 else row12302131) else (if w < 12974497 then row12436729 else row12974497)) else (if w < 13500313 then (if w < 13481563 then row13393927 else row13481563) else (if w < 13629811 then row13500313 else row13629811)))
private def rows13631383 (w : ℕ) : Row := (if w < 15366773 then (if w < 13744051 then (if w < 13631449 then row13631383 else row13631449) else (if w < 13851913 then row13744051 else row13851913)) else (if w < 16121761 then (if w < 15803131 then row15366773 else row15803131) else (if w < 16121887 then row16121761 else row16121887)))
private def rows16123903 (w : ℕ) : Row := (if w < 16777183 then (if w < 16248823 then (if w < 16248703 then row16123903 else row16248703) else (if w < 16646017 then row16248823 else row16646017)) else (if w < 17020441 then (if w < 17019253 then row16777183 else row17019253) else (if w < 17100677 then row17020441 else row17100677)))
private def rows17175463 (w : ℕ) : Row := (if w < 17235151 then (if w < 17211391 then (if w < 17209291 then row17175463 else row17209291) else (if w < 17232811 then row17211391 else row17232811)) else (if w < 18395569 then (if w < 17235317 then row17235151 else row17235317) else (if w < 18540533 then row18395569 else row18540533)))
private def rows18743153 (w : ℕ) : Row := (if w < 20986369 then (if w < 20143621 then (if w < 20117653 then row18743153 else row20117653) else (if w < 20148637 then row20143621 else row20148637)) else (if w < 21728821 then (if w < 21147871 then row20986369 else row21147871) else (if w < 22170013 then row21728821 else row22170013)))
private def rows22339327 (w : ℕ) : Row := (if w < 23630321 then (if w < 23065823 then (if w < 23065723 then row22339327 else row23065723) else (if w < 23093407 then row23065823 else row23093407)) else (if w < 25100287 then (if w < 25034561 then row23630321 else row25034561) else (if w < 25954441 then row25100287 else row25954441)))
private def rows26615107 (w : ℕ) : Row := (if w < 27697483 then (if w < 27259609 then (if w < 27241603 then row26615107 else row27241603) else (if w < 27487987 then row27259609 else row27487987)) else (if w < 31562177 then (if w < 27983129 then row27697483 else row27983129) else (if w < 31606261 then row31562177 else row31606261)))
private def rows32243773 (w : ℕ) : Row := (if w < 33554167 then (if w < 33292033 then (if w < 33288097 then row32243773 else row33288097) else (if w < 33548287 then row33292033 else row33548287)) else (if w < 34414591 then (if w < 34201343 then row33554167 else row34201343) else (if w < 34470523 then row34414591 else row34470523)))
private def rows34471673 (w : ℕ) : Row := (if w < 37486591 then (if w < 37412863 then (if w < 37408297 then row34471673 else row37408297) else (if w < 37481873 then row37412863 else row37481873)) else (if w < 40287241 then (if w < 39613183 then row37486591 else row39613183) else (if w < 43120691 then row40287241 else row43120691)))
private def rows43457641 (w : ℕ) : Row := (if w < 45088639 then (if w < 44678611 then (if w < 44340031 then row43457641 else row44340031) else (if w < 44678653 then row44678611 else row44678653)) else (if w < 46136981 then (if w < 46131667 then row45088639 else row46131667) else (if w < 46137211 then row46136981 else row46137211)))
private def rows47653531 (w : ℕ) : Row := (if w < 49209343 then (if w < 48119011 then (if w < 47660713 then row47653531 else row47660713) else (if w < 49203337 then row48119011 else row49203337)) else (if w < 50138623 then (if w < 49747297 then row49209343 else row49747297) else (if w < 50200543 then row50138623 else row50200543)))
private def rows50200573 (w : ℕ) : Row := (if w < 55890103 then (if w < 54493183 then (if w < 52230049 then row50200573 else row52230049) else (if w < 54525523 then row54493183 else row54525523)) else (if w < 63212521 then (if w < 57712853 then row55890103 else row57712853) else (if w < 64979203 then row63212521 else row64979203)))
private def rows65565007 (w : ℕ) : Row := (if w < 68307331 then (if w < 66584449 then (if w < 66576067 then row65565007 else row66576067) else (if w < 67108351 then row66584449 else row67108351)) else (if w < 68941037 then (if w < 68816581 then row68307331 else row68816581) else (if w < 68941267 then row68941037 else row68941267)))
private def rows71167561 (w : ℕ) : Row := (if w < 81311053 then (if w < 74161663 then (if w < 74153123 then row71167561 else row74153123) else (if w < 80593921 then row74161663 else row80593921)) else (if w < 84606463 then (if w < 81930733 then row81311053 else row81930733) else (if w < 86795221 then row84606463 else row86795221)))
private def rows88657811 (w : ℕ) : Row := (if w < 94521739 then (if w < 92263291 then (if w < 89357213 then row88657811 else row89357213) else (if w < 92274421 then row92263291 else row92274421)) else (if w < 97509343 then (if w < 95492623 then row94521739 else row95492623) else (if w < 98434321 then row97509343 else row98434321)))
private def rows99494467 (w : ℕ) : Row := (if w < 100278271 then (if w < 100138817 then (if w < 100126211 then row99494467 else row100126211) else (if w < 100266031 then row100138817 else row100266031)) else (if w < 106460419 then (if w < 103789759 then row100278271 else row103789759) else (if w < 107871433 then row106460419 else row107871433)))
private def rows107981953 (w : ℕ) : Row := (if w < 110815303 then (if w < 109951657 then (if w < 109051903 then row107981953 else row109051903) else (if w < 110789921 then row109951657 else row110789921)) else (if w < 115425601 then (if w < 110817773 then row110815303 else row110817773) else (if w < 124101247 then row115425601 else row124101247)))
private def rows126423757 (w : ℕ) : Row := (if w < 128958847 then (if w < 127640353 then (if w < 126578677 then row126423757 else row126578677) else (if w < 128958721 then row127640353 else row128958721)) else (if w < 131028181 then (if w < 129950473 then row128958847 else row129950473) else (if w < 133152769 then row131028181 else row133152769)))
private def rows133168771 (w : ℕ) : Row := (if w < 135999103 then (if w < 134936611 then (if w < 133520323 then row133168771 else row133520323) else (if w < 135998281 then row134936611 else row135998281)) else (if w < 136804019 then (if w < 136614661 then row135999103 else row136614661) else (if w < 137403703 then row136804019 else row137403703)))
private def rows137688703 (w : ℕ) : Row := (if w < 142335121 then (if w < 137882623 then (if w < 137862721 then row137688703 else row137862721) else (if w < 137886691 then row137882623 else row137886691)) else (if w < 149902531 then (if w < 147164551 then row142335121 else row147164551) else (if w < 159930367 then row149902531 else row159930367)))
private def rows160941223 (w : ℕ) : Row := (if w < 173830567 then (if w < 169213951 then (if w < 169212661 then row160941223 else row169212661) else (if w < 173551711 then row169213951 else row173551711)) else (if w < 183106187 then (if w < 177318289 then row173830567 else row177318289) else (if w < 184526581 then row183106187 else row184526581)))
private def rows184549013 (w : ℕ) : Row := (if w < 196870111 then (if w < 189011437 then (if w < 186997477 then row184549013 else row186997477) else (if w < 196845361 then row189011437 else row196845361)) else (if w < 200277443 then (if w < 198989569 then row196870111 else row198989569) else (if w < 200555743 then row200277443 else row200555743)))
private def rows200777791 (w : ℕ) : Row := (if w < 214059007 then (if w < 212920837 then (if w < 200801921 then row200777791 else row200801921) else (if w < 214058881 then row212920837 else row214058881)) else (if w < 230850059 then (if w < 215717353 then row214059007 else row215717353) else (if w < 232669183 then row230850059 else row232669183)))
private def rows255311743 (w : ℕ) : Row := (if w < 264970133 then (if w < 257917441 then (if w < 255658267 then row255311743 else row255658267) else (if w < 259979263 then row257917441 else row259979263)) else (if w < 272327413 then (if w < 266305411 then row264970133 else row266305411) else (if w < 275378143 then row272327413 else row275378143)))
private def rows275765071 (w : ℕ) : Row := (if w < 366215167 then (if w < 354631243 then (if w < 338385301 then row275765071 else row338385301) else (if w < 366169067 then row354631243 else row366169067)) else (if w < 381222241 then (if w < 369095837 then row366215167 else row369095837) else (if w < 400504843 then row381222241 else row400504843)))
private def rows425841673 (w : ℕ) : Row := (if w < 443159537 then (if w < 431433883 then (if w < 428605663 then row425841673 else row428605663) else (if w < 431488201 then row431433883 else row431488201)) else (if w < 496404991 then (if w < 443287289 then row443159537 else row443287289) else (if w < 515893753 then row496404991 else row515893753)))
private def rows519825433 (w : ℕ) : Row := (if w < 532672417 then (if w < 529309663 then (if w < 519962623 then row519825433 else row519962623) else (if w < 532610821 then row529309663 else row532610821)) else (if w < 547141781 then (if w < 536866807 then row532672417 else row536866807) else (if w < 547241983 then row547141781 else row547241983)))
private def rows550756351 (w : ℕ) : Row := (if w < 588658207 then (if w < 574530539 then (if w < 551524853 then row550756351 else row551524853) else (if w < 580749913 then row574530539 else row580749913)) else (if w < 655534849 then (if w < 639721459 then row588658207 else row639721459) else (if w < 676731871 then row655534849 else row676731871)))
private def rows676769311 (w : ℕ) : Row := (if w < 732428939 then (if w < 732336737 then (if w < 676854517 then row676769311 else row676854517) else (if w < 732340801 then row732336737 else row732340801)) else (if w < 738196051 then (if w < 738191861 then row732428939 else row738191861) else (if w < 738197503 then row738196051 else row738197503)))
private def rows747994249 (w : ℕ) : Row := (if w < 795955609 then (if w < 776850583 then (if w < 763940609 then row747994249 else row763940609) else (if w < 776854891 then row776850583 else row776854891)) else (if w < 803110019 then (if w < 801105761 then row795955609 else row801105761) else (if w < 862871881 then row803110019 else row862871881)))
private def rows862975579 (w : ℕ) : Row := (if w < 930671093 then (if w < 894421583 then (if w < 886306273 then row862975579 else row886306273) else (if w < 923404681 then row894421583 else row923404681)) else (if w < 1031669641 then (if w < 1011396511 then row930671093 else row1011396511) else (if w < 1039587403 then row1031669641 else row1039587403)))
private def rows1039603783 (w : ℕ) : Row := (if w < 1092907009 then (if w < 1059880531 then (if w < 1039786243 then row1039603783 else row1039786243) else (if w < 1073733343 then row1059880531 else row1073733343)) else (if w < 1103093273 then (if w < 1103060981 then row1092907009 else row1103060981) else (if w < 1138680967 then row1103093273 else row1138680967)))
private def rows1149071251 (w : ℕ) : Row := (if w < 1199430721 then (if w < 1186586623 then (if w < 1186585763 then row1149071251 else row1186585763) else (if w < 1197065503 then row1186586623 else row1197065503)) else (if w < 1287529783 then (if w < 1279441561 then row1199430721 else row1279441561) else (if w < 1289191807 then row1287529783 else row1289191807)))
private def rows1310904451 (w : ℕ) : Row := (if w < 1353707743 then (if w < 1353546367 then (if w < 1353538177 then row1310904451 else row1353538177) else (if w < 1353701287 then row1353546367 else row1353701287)) else (if w < 1418545931 then (if w < 1388719663 then row1353707743 else row1388719663) else (if w < 1418547317 then row1418545931 else row1418547317)))
private def rows1429716991 (w : ℕ) : Row := (if w < 1476212671 then (if w < 1464681601 then (if w < 1464680459 then row1429716991 else row1464680459) else (if w < 1464856481 then row1464681601 else row1464856481)) else (if w < 1495981091 then (if w < 1476392191 then row1476212671 else row1476392191) else (if w < 1512175297 then row1495981091 else row1512175297)))
private def rows1527881983 (w : ℕ) : Row := (if w < 1606222327 then (if w < 1604445943 then (if w < 1604440111 then row1527881983 else row1604440111) else (if w < 1604452351 then row1604445943 else row1604452351)) else (if w < 1714422271 then (if w < 1606405793 then row1606222327 else row1606405793) else (if w < 1861351423 then row1714422271 else row1861351423)))
private def rows1861353463 (w : ℕ) : Row := (if w < 2063339281 then (if w < 2022793021 then (if w < 2022788527 then row1861353463 else row2022788527) else (if w < 2022799477 then row2022793021 else row2022799477)) else (if w < 2063600521 then (if w < 2063599903 then row2063339281 else row2063599903) else (if w < 2130434143 then row2063600521 else row2130434143)))
private def rows2130702241 (w : ℕ) : Row := (if w < 2175984373 then (if w < 2147477503 then (if w < 2147074051 then row2130702241 else row2147074051) else (if w < 2147483647 then row2147477503 else row2147483647)) else (if w < 2178464383 then (if w < 2178451201 then row2175984373 else row2178451201) else (if w < 2188885259 then row2178464383 else row2188885259)))
private def rows2203019263 (w : ℕ) : Row := (if w < 2394418729 then (if w < 2354647691 then (if w < 2354632831 then row2203019263 else row2354632831) else (if w < 2354649077 then row2354647691 else row2354649077)) else (if w < 2575059583 then (if w < 2398086451 then row2394418729 else row2398086451) else (if w < 2707088863 then row2575059583 else row2707088863)))
private def rows2707402573 (w : ℕ) : Row := (if w < 3212444671 then (if w < 2929720831 then (if w < 2929363201 then row2707402573 else row2929363201) else (if w < 3208880221 then row2929720831 else row3208880221)) else (if w < 3451885033 then (if w < 3321272287 then row3212444671 else row3321272287) else (if w < 3455409313 then row3451885033 else row3455409313)))
private def rows4045560223 (w : ℕ) : Row := (if w < 4159168771 then (if w < 4126683103 then (if w < 4126679071 then row4045560223 else row4126679071) else (if w < 4158645193 then row4126683103 else row4158645193)) else (if w < 4260888607 then (if w < 4159689091 then row4159168771 else row4159689091) else (if w < 4261379209 then row4260888607 else row4261379209)))
private def rows4261412863 (w : ℕ) : Row := (if w < 4709297353 then (if w < 4406050807 then (if w < 4294434817 then row4261412863 else row4294434817) else (if w < 4645134847 then row4406050807 else row4645134847)) else (if w < 5117771671 then (if w < 4788846463 then row4709297353 else row4788846463) else (if w < 5414803861 then row5117771671 else row5414803861)))
private def rows5718867967 (w : ℕ) : Row := (if w < 6214878793 then (if w < 5905534877 then (if w < 5859396587 then row5718867967 else row5859396587) else (if w < 5983924363 then row5905534877 else row5983924363)) else (if w < 6416989261 then (if w < 6367605121 then row6214878793 else row6367605121) else (if w < 6417760441 then row6416989261 else row6417760441)))
private def rows6417797167 (w : ℕ) : Row := (if w < 7445368831 then (if w < 6633216223 then (if w < 6417809407 then row6417797167 else row6417809407) else (if w < 7387245301 then row6633216223 else row7387245301)) else (if w < 7942479871 then (if w < 7942478581 then row7445368831 else row7942478581) else (if w < 8091170797 then row7942479871 else row8091170797)))
private def rows8091172087 (w : ℕ) : Row := (if w < 8522758417 then (if w < 8253357127 then (if w < 8169964321 then row8091172087 else row8169964321) else (if w < 8318158873 then row8253357127 else row8318158873)) else (if w < 8522760703 then (if w < 8522760577 then row8522758417 else row8522760577) else (if w < 8545356413 then row8522760703 else row8545356413)))
private def rows8545403801 (w : ℕ) : Row := (if w < 9418531201 then (if w < 9109443241 then (if w < 8588877823 then row8545403801 else row8588877823) else (if w < 9291427441 then row9109443241 else row9291427441)) else (if w < 9491590691 then (if w < 9418531327 then row9418531201 else row9418531327) else (if w < 9492692983 then row9491590691 else row9492692983)))
private def rows9576510331 (w : ℕ) : Row := (if w < 10487070361 then (if w < 10235543341 then (if w < 9592297777 then row9576510331 else row9592297777) else (if w < 10405203091 then row10235543341 else row10405203091)) else (if w < 10745020801 then (if w < 10487133823 then row10487070361 else row10487133823) else (if w < 11125391983 then row10745020801 else row11125391983)))
private def rows11712634939 (w : ℕ) : Row := (if w < 12599664433 then (if w < 11717437957 then (if w < 11717387791 then row11712634939 else row11717387791) else (if w < 11811066773 then row11717437957 else row11811066773)) else (if w < 12735340417 then (if w < 12599687167 then row12599664433 else row12599687167) else (if w < 12834039727 then row12735340417 else row12834039727)))
private def rows13371095299 (w : ℕ) : Row := (if w < 16182142969 then (if w < 14073857171 then (if w < 13807621609 then row13371095299 else row13807621609) else (if w < 14419948961 then row14073857171 else row14419948961)) else (if w < 17043546271 then (if w < 16634350393 then row16182142969 else row16634350393) else (if w < 17271781687 then row17043546271 else row17271781687)))
private def rows17648975861 (w : ℕ) : Row := (if w < 21490171777 then (if w < 19155235657 then (if w < 18837062623 then row17648975861 else row18837062623) else (if w < 20810406181 then row19155235657 else row20810406181)) else (if w < 21659343253 then (if w < 21659089537 then row21490171777 else row21659089537) else (if w < 21659344543 then row21659343253 else row21659344543)))
private def rows23434775573 (w : ℕ) : Row := (if w < 23622252533 then (if w < 23434875913 then (if w < 23434875787 then row23434775573 else row23434875787) else (if w < 23437724651 then row23434875913 else row23437724651)) else (if w < 25470664831 then (if w < 23622320117 then row23622252533 else row23622320117) else (if w < 25667743897 then row25470664831 else row25667743897)))
private def rows27399536767 (w : ℕ) : Row := (if w < 28369349887 then (if w < 27917207539 then (if w < 27615079441 then row27399536767 else row27615079441) else (if w < 27917287411 then row27917207539 else row27917287411)) else (if w < 32404470517 then (if w < 32364285937 then row28369349887 else row32364285937) else (if w < 33013432567 then row32404470517 else row33013432567)))
private def rows33017011243 (w : ℕ) : Row := (if w < 33273350167 then (if w < 33272825881 then (if w < 33268637323 then row33017011243 else row33268637323) else (if w < 33273151843 then row33272825881 else row33273151843)) else (if w < 35297590591 then (if w < 34181425651 then row33273350167 else row34181425651) else (if w < 35297951743 then row35297590591 else row35297951743)))
private def rows36437791231 (w : ℕ) : Row := (if w < 43313056417 then (if w < 38374885177 then (if w < 37965992017 then row36437791231 else row37965992017) else (if w < 42974933227 then row38374885177 else row42974933227)) else (if w < 45745097123 then (if w < 43318429597 then row43313056417 else row43318429597) else (if w < 45750856481 then row45745097123 else row45750856481)))
private def rows46869774677 (w : ℕ) : Row := (if w < 50398371601 then (if w < 48395130367 then (if w < 46875541493 then row46869774677 else row46875541493) else (if w < 49718246923 then row48395130367 else row49718246923)) else (if w < 51341853049 then (if w < 51335389867 then row50398371601 else row51335389867) else (if w < 51342474751 then row51341853049 else row51342474751)))
private def rows54792103141 (w : ℕ) : Row := (if w < 64729376671 then (if w < 55230172873 then (if w < 54799001527 then row54792103141 else row54799001527) else (if w < 57679172569 then row55230172873 else row57679172569)) else (if w < 66026856991 then (if w < 65359324993 then row64729376671 else row65359324993) else (if w < 66042273259 then row66026856991 else row66042273259)))
private def rows66537591961 (w : ℕ) : Row := (if w < 69631119049 then (if w < 68182084489 then (if w < 66545588299 then row66537591961 else row66545588299) else (if w < 68362851301 then row68182084489 else row68362851301)) else (if w < 72875545927 then (if w < 70595903477 then row69631119049 else row70595903477) else (if w < 76621394761 then row72875545927 else row76621394761)))
private def rows76749770353 (w : ℕ) : Row := (if w < 91501887487 then (if w < 86625947587 then (if w < 82529017033 then row76749770353 else row82529017033) else (if w < 86637542911 then row86625947587 else row86637542911)) else (if w < 94477656053 then (if w < 94477205503 then row91501887487 else row94477205503) else (if w < 99437328121 then row94477656053 else row99437328121)))
private def rows106967076889 (w : ℕ) : Row := (if w < 133093392739 then (if w < 114633010729 then (if w < 106967140351 then row106967076889 else row106967140351) else (if w < 129457969987 then row114633010729 else row129457969987)) else (if w < 137422045183 then (if w < 136364134561 then row133093392739 else row136364134561) else (if w < 137437872127 then row137422045183 else row137437872127)))
private def rows145751164927 (w : ℕ) : Row := (if w < 166484865277 then (if w < 153241880689 then (if w < 147082048289 then row145751164927 else row147082048289) else (if w < 165056252281 then row153241880689 else row165056252281)) else (if w < 171920334847 then (if w < 167795604481 then row166484865277 else row167795604481) else (if w < 178003572659 then row171920334847 else row178003572659)))
private def rows183003425923 (w : ℕ) : Row := (if w < 266153537953 then (if w < 205596450817 then (if w < 188955219967 then row183003425923 else row188955219967) else (if w < 261438842689 then row205596450817 else row261438842689)) else (if w < 274842181897 then (if w < 266185206811 then row266153537953 else row266185206811) else (if w < 274842255427 then row274842181897 else row274842255427)))
private def rows274842517603 (w : ℕ) : Row := (if w < 346550171647 then (if w < 278524314241 then (if w < 274842779647 then row274842517603 else row274842779647) else (if w < 282345182867 then row278524314241 else row282345182867)) else (if w < 410685740041 then (if w < 366006851837 then row346550171647 else row366006851837) else (if w < 410732376217 then row410685740041 else row410732376217)))
private def rows410738229247 (w : ℕ) : Row := (if w < 476443620587 then (if w < 441841382161 then (if w < 441788876833 then row410738229247 else row441788876833) else (if w < 441843891487 then row441841382161 else row441843891487)) else (if w < 528147939511 then (if w < 476505055681 then row476443620587 else row476505055681) else (if w < 549686607871 then row528147939511 else row549686607871)))
private def rows583004659711 (w : ℕ) : Row := (if w < 772800114217 then (if w < 687681339391 then (if w < 588324472579 then row583004659711 else row588324472579) else (if w < 693090699937 then row687681339391 else row693090699937)) else (if w < 883576068163 then (if w < 789289606711 then row772800114217 else row789289606711) else (if w < 916952171497 then row883576068163 else row916952171497)))
private def rows1064730364729 (w : ℕ) : Row := (if w < 1767379041481 then (if w < 1099364566081 then (if w < 1093810609331 then row1064730364729 else row1093810609331) else (if w < 1711498512769 then row1099364566081 else row1711498512769)) else (if w < 1845751649291 then (if w < 1815618775091 then row1767379041481 else row1815618775091) else (if w < 2112861765631 then row1845751649291 else row2112861765631)))
private def rows2772379159201 (w : ℕ) : Row := (if w < 3812028841471 then (if w < 3063767456651 then (if w < 2927688917483 then row2772379159201 else row2927688917483) else (if w < 3507142786249 then row3063767456651 else row3507142786249)) else (if w < 4518056138387 then (if w < 4258959241633 then row3812028841471 else row4258959241633) else (if w < 4859677645163 then row4518056138387 else row4859677645163)))
private def rows5501450715127 (w : ℕ) : Row := (if w < 7623997699307 then (if w < 6363959912473 then (if w < 5544725434249 then row5501450715127 else row5544725434249) else (if w < 7069456353313 then row6363959912473 else row7069456353313)) else (if w < 8794951649443 then (if w < 8517926610019 then row7623997699307 else row8517926610019) else (if w < 12093010226891 then row8794951649443 else row12093010226891)))
private def rows12254992325761 (w : ℕ) : Row := (if w < 17035987771651 then (if w < 15248115365887 then (if w < 13143623335903 then row12254992325761 else row13143623335903) else (if w < 16900734056419 then row15248115365887 else row16900734056419)) else (if w < 34067652857983 then (if w < 18826483640459 then row17035987771651 else row18826483640459) else (if w < 34071178172641 then row34067652857983 else row34071178172641)))
private def rows35184094183423 (w : ℕ) : Row := (if w < 77764019886443 then (if w < 46848551657963 then (if w < 46843022679727 then row35184094183423 else row46843022679727) else (if w < 70368542818303 then row46848551657963 else row70368542818303)) else (if w < 118128105554623 then (if w < 96757023199231 then row77764019886443 else row96757023199231) else (if w < 203647647991807 then row118128105554623 else row203647647991807)))
private def rows210270158004223 (w : ℕ) : Row := (if w < 311058526896127 then (if w < 210296631099769 then (if w < 210296029436281 then row210270158004223 else row210296029436281) else (if w < 289157867896831 then row210296631099769 else row289157867896831)) else (if w < 354865230215809 then (if w < 354864214938241 then row311058526896127 else row354864214938241) else (if w < 374744181437813 then row354865230215809 else row374744181437813)))
private def rows407295295983613 (w : ℕ) : Row := (if w < 578315735793661 then (if w < 487939691773951 then (if w < 417307377435001 then row407295295983613 else row417307377435001) else (if w < 562879086460927 then row487939691773951 else row562879086460927)) else (if w < 709728429876481 then (if w < 704185691372161 then row578315735793661 else row704185691372161) else (if w < 841186524790783 then row709728429876481 else row841186524790783)))
private def rows2281671182262271 (w : ℕ) : Row := (if w < 3619579773739009 then (if w < 3338459019480007 then row2281671182262271 else row3338459019480007) else (if w < 7182624164825089 then row3619579773739009 else row7182624164825089))
private def rows (w : ℕ) : Row := (if w < 65565007 then (if w < 580093 then (if w < 13429 then (if w < 1117 then (if w < 163 then (if w < 33 then rows1 w else (if w < 83 then rows33 w else rows83 w)) else (if w < 523 then (if w < 311 then rows163 w else rows311 w) else (if w < 761 then rows523 w else rows761 w))) else (if w < 4201 then (if w < 2021 then (if w < 1487 then rows1117 w else rows1487 w) else (if w < 3193 then rows2021 w else rows3193 w)) else (if w < 7927 then (if w < 5503 then rows4201 w else rows5503 w) else (if w < 9151 then rows7927 w else rows9151 w)))) else (if w < 78091 then (if w < 31991 then (if w < 16841 then rows13429 w else (if w < 23281 then rows16841 w else rows23281 w)) else (if w < 52321 then (if w < 43307 then rows31991 w else rows43307 w) else (if w < 66047 then rows52321 w else rows66047 w))) else (if w < 171413 then (if w < 109303 then (if w < 95231 then rows78091 w else rows95231 w) else (if w < 134651 then rows109303 w else rows134651 w)) else (if w < 290047 then (if w < 216449 then rows171413 w else rows216449 w) else (if w < 503809 then rows290047 w else rows503809 w))))) else (if w < 8605567 then (if w < 2096893 then (if w < 1040257 then (if w < 737161 then rows580093 w else (if w < 825019 then rows737161 w else rows825019 w)) else (if w < 1566847 then (if w < 1171313 then rows1040257 w else rows1171313 w) else (if w < 1717879 then rows1566847 w else rows1717879 w))) else (if w < 5766431 then (if w < 3348481 then (if w < 2883221 then rows2096893 w else rows2883221 w) else (if w < 4308203 then rows3348481 w else rows4308203 w)) else (if w < 6815731 then (if w < 6160337 then rows5766431 w else rows6160337 w) else (if w < 7766609 then rows6815731 w else rows7766609 w)))) else (if w < 18743153 then (if w < 12029753 then (if w < 9995647 then rows8605567 w else (if w < 11085007 then rows9995647 w else rows11085007 w)) else (if w < 16123903 then (if w < 13631383 then rows12029753 w else rows13631383 w) else (if w < 17175463 then rows16123903 w else rows17175463 w))) else (if w < 34471673 then (if w < 26615107 then (if w < 22339327 then rows18743153 w else rows22339327 w) else (if w < 32243773 then rows26615107 w else rows32243773 w)) else (if w < 47653531 then (if w < 43457641 then rows34471673 w else rows43457641 w) else (if w < 50200573 then rows47653531 w else rows50200573 w)))))) else (if w < 5718867967 then (if w < 550756351 then (if w < 137688703 then (if w < 99494467 then (if w < 71167561 then rows65565007 w else (if w < 88657811 then rows71167561 w else rows88657811 w)) else (if w < 126423757 then (if w < 107981953 then rows99494467 w else rows107981953 w) else (if w < 133168771 then rows126423757 w else rows133168771 w))) else (if w < 255311743 then (if w < 184549013 then (if w < 160941223 then rows137688703 w else rows160941223 w) else (if w < 200777791 then rows184549013 w else rows200777791 w)) else (if w < 425841673 then (if w < 275765071 then rows255311743 w else rows275765071 w) else (if w < 519825433 then rows425841673 w else rows519825433 w)))) else (if w < 1429716991 then (if w < 862975579 then (if w < 676769311 then rows550756351 w else (if w < 747994249 then rows676769311 w else rows747994249 w)) else (if w < 1149071251 then (if w < 1039603783 then rows862975579 w else rows1039603783 w) else (if w < 1310904451 then rows1149071251 w else rows1310904451 w))) else (if w < 2203019263 then (if w < 1861353463 then (if w < 1527881983 then rows1429716991 w else rows1527881983 w) else (if w < 2130702241 then rows1861353463 w else rows2130702241 w)) else (if w < 4045560223 then (if w < 2707402573 then rows2203019263 w else rows2707402573 w) else (if w < 4261412863 then rows4045560223 w else rows4261412863 w))))) else (if w < 76749770353 then (if w < 17648975861 then (if w < 8545403801 then (if w < 6417797167 then rows5718867967 w else (if w < 8091172087 then rows6417797167 w else rows8091172087 w)) else (if w < 11712634939 then (if w < 9576510331 then rows8545403801 w else rows9576510331 w) else (if w < 13371095299 then rows11712634939 w else rows13371095299 w))) else (if w < 36437791231 then (if w < 27399536767 then (if w < 23434775573 then rows17648975861 w else rows23434775573 w) else (if w < 33017011243 then rows27399536767 w else rows33017011243 w)) else (if w < 54792103141 then (if w < 46869774677 then rows36437791231 w else rows46869774677 w) else (if w < 66537591961 then rows54792103141 w else rows66537591961 w)))) else (if w < 1064730364729 then (if w < 183003425923 then (if w < 106967076889 then rows76749770353 w else (if w < 145751164927 then rows106967076889 w else rows145751164927 w)) else (if w < 410738229247 then (if w < 274842517603 then rows183003425923 w else rows274842517603 w) else (if w < 583004659711 then rows410738229247 w else rows583004659711 w))) else (if w < 35184094183423 then (if w < 5501450715127 then (if w < 2772379159201 then rows1064730364729 w else rows2772379159201 w) else (if w < 12254992325761 then rows5501450715127 w else rows12254992325761 w)) else (if w < 407295295983613 then (if w < 210270158004223 then rows35184094183423 w else rows210270158004223 w) else (if w < 2281671182262271 then rows407295295983613 w else rows2281671182262271 w)))))))

private abbrev closeState := certifyState rows (fun _ => false) (fun _ _ => rfl)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed0 : Closed := closeState [] 32 4976811455 8573091840 [31, 11, 7, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed1 : Closed := closeState [] 131072 820048433214025595220857408273716319075756365 1556791038981914849716575407342494348612730880 [131071, 63463, 18301, 8191, 751, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed2 : Closed := closeState [closed1] 18302 98585329486291671027194794993394005 187151346260992479548733234987663360 [18301, 8191, 7933, 751, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed3 : Closed := closeState [] 165248 76589060905414662880107322762002190004545 145396668398074350946073933097862504120320 [165247, 131071, 8191, 7933, 6007, 13, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed4 : Closed := closeState [closed3] 131072 463482307729729815852071884887484735 879869459225372476193805269037219840 [131071, 8191, 7933, 6007, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed5 : Closed := closeState [] 524288 2118958787015903176997660780431623416725867973278454640085 4022700963403161774064406156453820787160293112082144952320 [524287, 524221, 131071, 63463, 6007, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed6 : Closed := closeState [] 1048574 2801570681734853850933074881802027620393810695810880364235737995 5318605699956419418852700188203506066015334258882210163043860480 [1048573, 1048447, 165247, 131071, 63463, 6007, 13, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed7 : Closed := closeState [closed6] 524288 2548334487895166288114124928853166870961904383629145 4837843488323870711318648502418274234658711656202240 [524287, 165247, 131071, 63463, 8191, 6007, 13, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed8 : Closed := closeState [closed5, closed7] 131072 29413977695451843303420038030614443737305 55840035360279038829163657594178119925760 [131071, 63463, 8191, 6007, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed9 : Closed := closeState [closed8] 63464 224412552703892114223741621187100455 426025660402519522317227612260270080 [63463, 8191, 6007, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed10 : Closed := closeState [closed4, closed9] 8192 3536116362351167045739117614785 6712871240427951631117288734720 [8191, 7933, 6007, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed11 : Closed := closeState [closed2, closed10] 3968 9059297789736279085 17190806554442465280 [3967, 751, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed12 : Closed := closeState [] 2288 5222741125567650685 9912440876150292480 [2287, 751, 31, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed13 : Closed := closeState [] 1034 3141179248372165 5956995718840320 [1033, 31, 13, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed14 : Closed := closeState [] 126944 874378488486209325874255 1659917946044370407915520 [126943, 571, 47, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed15 : Closed := closeState [closed14] 572 1736314957231855 3295359333826560 [571, 47, 31, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed16 : Closed := closeState [closed11, closed12, closed13, closed15] 48 3040831799005 5761117716480 [47, 31, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed17 : Closed := closeState [] 192 753802793408665 1428757193687040 [191, 61, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed18 : Closed := closeState [] 1532 1127008784396738808565 2136323476231060193280 [1531, 487, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed19 : Closed := closeState [] 37412864 88655732413445361952017910049788182774114197134858264069834618405 168307364652256506899014998044387967085844094820440385770938695680 [37412863, 33554167, 524287, 15583, 8191, 383, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed20 : Closed := closeState [closed19] 4194272 70621903106593275267241631216984350811742641151805 134071259726609099968388128099298486311286829219840 [4194271, 524287, 15583, 8191, 4567, 383, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed21 : Closed := closeState [] 1048448 33671333875561385238893067294692272398288355 63922842202907681776951825356285960907653120 [1048447, 131071, 15583, 4567, 383, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed22 : Closed := closeState [closed20, closed21] 15584 245023210972646994583362154402915 465156672266836858096626192875520 [15583, 8191, 4567, 383, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed23 : Closed := closeState [] 15584 273201927214404224335227268485145 518645147031895490949045855191040 [15583, 9133, 383, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed24 : Closed := closeState [] 3062 7891417982834634279237801595 14966774643894230441451847680 [3061, 1951, 571, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed25 : Closed := closeState [closed18, closed22, closed23, closed24] 384 1511552198301145 2857514387374080 [383, 61, 13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed26 : Closed := closeState [] 264 1037958820243345 1964541141319680 [263, 61, 13, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed27 : Closed := closeState [] 268928 6250700165762730263406997082568098586921576805 11866516471080007250381915050165191261196124160 [268927, 165247, 131071, 126943, 13183, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed28 : Closed := closeState [closed27] 131072 140656781668040609367553192077887845 267024439675388558942347566136688640 [131071, 126943, 13183, 191, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed29 : Closed := closeState [] 1075694 23693888624902877750295279014977662370821174800857901632165 44981317438125838166954286063325041545435200243781578260480 [1075693, 1048573, 131071, 13183, 3967, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed30 : Closed := closeState [] 165248 12309915545617185207705955827381393032155 23369589092592023353569123097911660380160 [165247, 131071, 67231, 13183, 3967, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed31 : Closed := closeState [closed29, closed30] 131072 74494033450635625504281202245011365 141421312769849095623360785594449920 [131071, 67231, 13183, 3967, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed32 : Closed := closeState [closed31] 67232 568348707575555428006814644315 1078958990248482480036627087360 [67231, 13183, 3967, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed33 : Closed := closeState [closed28, closed32] 13184 8453670294589630200455365 16048295309502654688788480 [13183, 3967, 191, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed34 : Closed := closeState [] 26162 16775883226637284053258955 31845836004794330398064640 [26161, 3967, 191, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed35 : Closed := closeState [] 131072 94773292325418882035393819590832660336589385 179919618116245455793770535531962650213744640 [131071, 67231, 62983, 16381, 103, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed36 : Closed := closeState [closed35] 62984 10754984378484030618049991835345385 20417029844726789433835919675228160 [62983, 16381, 191, 103, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed37 : Closed := closeState [closed36] 16382 170760115880222133243097214095 324162165704413651623204618240 [16381, 7873, 191, 103, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed38 : Closed := closeState [] 1048574 85695429634228348243431504955613251912193582703813110819712805 162687397737627274686063031673491438764032776414629462351544320 [1048573, 524221, 131071, 62983, 13183, 191, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed39 : Closed := closeState [closed38] 262112 297355164575689356847035282966770432073357955 564507435803089026460035873501522032465018880 [262111, 131071, 62983, 13183, 191, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed40 : Closed := closeState [] 4194272 412239306853865328875873224730116618364331446599071304195 782610163029758902421577700901552700065504660671923486720 [4194271, 524287, 165247, 62983, 13183, 8191, 191, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed41 : Closed := closeState [closed40] 165248 187466565236250821792683402849975443948656035 355892613659767028768114424461220824764907520 [165247, 131071, 62983, 13183, 8191, 191, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed42 : Closed := closeState [closed39, closed41] 62984 8655329898147547502457300675499555 16431334481313514338645633316945920 [62983, 13183, 8191, 191, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed43 : Closed := closeState [] 262112 317410810370864696031993222125636170374925435 602581035245670034087405243351554827998986240 [262111, 131071, 67231, 13183, 7873, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed44 : Closed := closeState [] 524288 104915375550395407185170385274700653135297355934565 199174935171131470845375762965280562159225908756480 [524287, 165247, 131071, 67231, 13183, 8191, 7873] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed45 : Closed := closeState [closed43, closed44] 67232 9239103954755374722348995470436635 17539557345479331195475409932124160 [67231, 13183, 8191, 7873, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed46 : Closed := closeState [closed42, closed45] 13184 137423271329526181707084462085 260881088551275154620945530880 [13183, 8191, 7873, 191, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed47 : Closed := closeState [closed33, closed34, closed37, closed46] 192 161647448206208965 306767996167127040 [191, 127, 103, 31, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed48 : Closed := closeState [] 262112 829545732958406317783560764281931176234454569185471826585 1574807747627159130073865604028784673401273777266171576320 [262111, 131071, 12241, 7933, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed49 : Closed := closeState [] 200555744 2330734910841309474534960016800227096134847412655826860365685784339462407894473392257180500906219136749782099210340115308454735 4424754518328326939308944661770548210130751588775123090677012877589463528155981373559447443022568848406046112660925720570101760 [200555743, 67108351, 8123383, 1048573, 262111, 165247, 144847, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed50 : Closed := closeState [closed49] 67108352 11621382045595719861958577854338616950674144557684527938777030106484970654240868047628935267668795386975191726174304145 22062467172859067747812521698558522512976499884117620139949783126577833283877331249906497033675429652147216051119063040 [67108351, 8123383, 6267367, 1048573, 262111, 165247, 144847, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed51 : Closed := closeState [closed50] 1048574 3401411336947639691770912863287420581870713904438963011294091469631335050516779664515981459791695 6457364824465198847274287194474405031494318252466576896053639872460634659783927038914233064488960 [1048573, 1015423, 783421, 262111, 165247, 144847, 131071, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed52 : Closed := closeState [] 33554168 3954120439794068056720912720706140771641768383106857969699262121958043531623711133074809740407347917995373680455 7506650414159133962573482433193223610925990155753378643395384733572377070142980424278318317807141964761194823680 [33554167, 16777183, 783421, 524221, 165247, 144847, 7933, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed53 : Closed := closeState [closed52] 783422 1674664840599005515699100637319025589528317758500731395469052180834359229051165592219256305 3179245445227911335733561957954087569761948871905271728575844471248498183596372514696069120 [783421, 524287, 524221, 165247, 144847, 131071, 7933, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed54 : Closed := closeState [closed51, closed53] 391712 7777664221366954707171120740498649927685604707770696604572008112332739415 14765329190504855080981064401292017094826012869242145640275861736637071360 [391711, 262111, 165247, 144847, 131071, 7933, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed55 : Closed := closeState [closed54] 165248 75752710149762685566868647878871243196512327511192127762998615 143810088459594032798810702942721802204038855318999141911101440 [165247, 144847, 131071, 12241, 8191, 7933, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed56 : Closed := closeState [closed55] 144848 458421091758172224408725410318318899565573520313180437545 870268254136776437831687542013953586149537999364586209280 [144847, 131071, 12241, 8191, 7933, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed57 : Closed := closeState [] 262112 137079943734177768794780065615296281079214914194191662927691495 260233830679892791926446143334548609710213689145680320643727360 [262111, 165247, 131071, 12241, 7933, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed58 : Closed := closeState [closed57] 165248 522984322421332064639713959411456524446570018786665431545 992834477932688285642954703846251257898202635307350753280 [165247, 131071, 12241, 8191, 7933, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed59 : Closed := closeState [] 262112 81234924991417855481590754963836674295111432596625699561989295 154217773109632439289873510871330825496839938460121650125864960 [262111, 131071, 97927, 7933, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed60 : Closed := closeState [] 524222 6168317260816347957548555644859968353109297880172172457972347485755503165 11710142329869099989503739141433033660746093929033719124946584514341109760 [524221, 144847, 131071, 97927, 7933, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed61 : Closed := closeState [closed60] 144848 44891802252602531419673253256242014877757918123708820707469215 85223629591106243003981497614342446784451957201775198302371840 [144847, 131071, 97927, 8191, 7933, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed62 : Closed := closeState [] 524288 26850984228686866725563963233496951405188073956634145867111559030705 50974579624505402162645968218098600867767353433327269087650166865920 [524287, 165247, 131071, 97927, 8191, 7933, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed63 : Closed := closeState [] 4261412864 1041092318197950131853457814015662126310341544500634202202469052144415634312619250003237959724540426116229086120678400482255955 1976448697828836271821099855904378568721222997297823359400680572714608886269836821498194726751179942889803452905813209524469760 [4261412863, 2147483647, 2147477503, 4194271, 1685503, 1015423, 262111, 165247, 97927, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed64 : Closed := closeState [closed63] 1685504 12630503213160278100690860865950972692070903240630462384367999082988030188754627156348968435 23978215198877646937848797875704393499732082636866379535575564164621866296265923467841372160 [1685503, 1048573, 1015423, 262111, 165247, 131071, 97927, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed65 : Closed := closeState [closed64] 524288 7037938327165343324304295967095119429765251252847332607374477849097118255 13361049014538359971655460021582260470652236543116277155102160537560023040 [524287, 262111, 165247, 131071, 97927, 7933, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed66 : Closed := closeState [] 33554168 875169855991548606033353002080892086798792227224184391344770716736428640290901789246913239331205205 1661455269728658716923976086300239630258565102712151807368564255904427892697807458130072952551505920 [33554167, 1685503, 524287, 524221, 165247, 97927, 7933, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed67 : Closed := closeState [closed66] 4194272 26082300180229436362802658819719532503929906149188099091977777804361188292676190985367428115 49515615160794888936717968578456173619282263315608117816199890752899249139415629621037629440 [4194271, 1685503, 524287, 524221, 165247, 97927, 7933, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed68 : Closed := closeState [closed67] 1685504 6218553875090435587686789627975763250378887332074655903726244156460368987286751615565 11805532679042963579071163858342085019589159528902302429646882880485397499116802539520 [1685503, 524287, 524221, 165247, 131071, 97927, 7933, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed69 : Closed := closeState [closed68] 524222 7037052354540439573764221382881075827916713130439781163314093526125081165 13359367058752685815927827002399245736019624223910333715061120607987957760 [524221, 165247, 131071, 97927, 7933, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed70 : Closed := closeState [closed59, closed61, closed62, closed65, closed69] 131072 309925661232904591877451747404102362339281573824164951345 588365939406179187865773069799668941127609336696227758080 [131071, 97927, 8191, 7933, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed71 : Closed := closeState [closed70] 97928 2364563185089795544990514663076518545973415735167695 4488875880479272368360695417783118752499460881776640 [97927, 8191, 7933, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed72 : Closed := closeState [] 524288 105303977067164584572424549729450423756631854876419044148447535 199911601062434120727143438514937423972739175263446026965483520 [524287, 131071, 63463, 12241, 8191, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed73 : Closed := closeState [] 92263292 1630379075836204477754330961011373312094815408612907433085753291767827685125193415829475753766774134974998040800421927855 3095172756528963711845956701310503040659375722134932367772802680909089080854107489185525486761666094256208730354792529920 [92263291, 33554167, 1685503, 1048573, 783421, 63463, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed74 : Closed := closeState [closed73] 4194272 526639208795883804286425242790557806823424706072857025995998548965687746891902608920515299821152944048715 999791575773481494048403331479042995014995666002393077483722930036347830990061142443128110953307381432320 [4194271, 2096893, 1685503, 1048573, 783421, 63463, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed75 : Closed := closeState [closed74] 2096894 125561559755171710241523555056542080095307314685402308528943062802972851990704131640639171818214165 238370705517782703183866790584645677489441711458482682449713068212158827798974683197257619666370560 [2096893, 1685503, 1048573, 783421, 131071, 63463, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed76 : Closed := closeState [closed75] 1048574 35526375532642781705067081803222888321063769219967382291464332604262865171580344880135 67444512109211283673176885190536775767086018111353455548459898815481378304537720258560 [1048573, 1048447, 783421, 131071, 63463, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed77 : Closed := closeState [] 1048448 30792904495656779746200200814747818175889499810282369440722913639496878546785037368685 58458333940786443421578483332422905937756292607633936206310148331957179380163317596160 [1048447, 908863, 783421, 524287, 131071, 63463, 823, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed78 : Closed := closeState [closed76, closed77] 783422 32315118297742393978845877387642376747954734478436949727169896951540439085 61348032198251101513539914972129912372629629378182837077201230167833313280 [783421, 524287, 131071, 63463, 8191, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed79 : Closed := closeState [closed78] 524288 41248726160956106587448992799072754940134020505496980202432532382385 78307773075368194298270810587563168219209607820794970114703480586240 [524287, 391711, 131071, 63463, 8191, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed80 : Closed := closeState [] 524288 27601330733051576426862771154135980021274532113513072080793731846385 52399229577676732252033020956027278072342610706652365019976816394240 [524287, 262111, 131071, 63463, 12241, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed81 : Closed := closeState [] 4194272 63635519515118785916448324195529200962328841014382439840083008856745047342606010502055 120808035105014162502539118878256846694078161838896395793848608574195676735462011043840 [4194271, 1048573, 524221, 63463, 12241, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed82 : Closed := closeState [] 1566848 22671018222425358421327845698920511227551757952910767037337095340867977330158995 43039479667660085316063710467638338475928857288088256988805566823298086931005440 [1566847, 524287, 524221, 131071, 63463, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed83 : Closed := closeState [] 908864 13150517973157671764303272639548081335195059497421470291518766339525998696886355 24965429734516823444711247134667594342646258571527707601422590248249984989265920 [908863, 524287, 524221, 131071, 63463, 12241, 823, 127] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed84 : Closed := closeState [closed81, closed82, closed83] 524288 14469197198211030446066428757192317582732556499077936159265770902243791085 27468828927668851934625254311610531765639588069862716095502286643821281280 [524287, 524221, 131071, 63463, 12241, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed85 : Closed := closeState [] 391712 20621806115303957667733212823430218315757339489089599738005698205905 39149107010518852508370129975752558037325799417732641614351575285760 [391711, 262111, 131071, 63463, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed86 : Closed := closeState [closed80, closed84, closed85] 262112 52645460850739340145498116783624198237367190324217598530563855 99943598895410027031007806694082790512738439000420312919572480 [262111, 131071, 63463, 12241, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed87 : Closed := closeState [] 1048448 30502235549721403554871495839852602062768671057544744883536654575745 57906521651209406381549675136098016160756549649331525943096938332160 [1048447, 144847, 131071, 63463, 12241, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed88 : Closed := closeState [closed87] 144848 29092777746248883877650940715031472323129992319635370107918335 55230704480536379850550218166373550391394279591674099185745920 [144847, 131071, 63463, 12241, 8191, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed89 : Closed := closeState [] 1048574 18246393149030791288486951667334452544050722499238614995234390633444611085 34639633966031496609047132381631274851402904483819035734346578841871319040 [1048573, 165247, 131071, 63463, 12241, 8191, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed90 : Closed := closeState [] 100278272 2059810582932799454690787592556138476125456112728883378994183502858289146970656787542974301314545 3910421642522554400089621508188633504074198073603686937640343821526197206091737248323109314887680 [100278271, 67108351, 16777183, 1048447, 165247, 63463, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed91 : Closed := closeState [closed90] 67108352 20540946332558919515981558881845285068042867559302886055885262549633401108109021819322895 38995702304508741435927630545813887818830763992459771720441531157678875899374664616509440 [67108351, 16777183, 1048447, 165247, 63463, 12241, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed92 : Closed := closeState [closed91] 16777184 306086292189759207702504251398537345494346412405557187001737869399195952648412145 581085679238684648908195965620104749686458758404017606041667230297636811277598720 [16777183, 1048447, 165247, 131071, 63463, 12241, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed93 : Closed := closeState [] 4194272 123016785643405394114341847344474732789411968620945170801882667283247865791638385 233539630098449854712339844579867313268514260797796329419780230293702369062420480 [4194271, 1685503, 524287, 165247, 63463, 12241, 8191, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed94 : Closed := closeState [closed89, closed92, closed93] 524288 17401166298417746106839439569142494174512144122763617788398509816145 33034992252365113581918998927716379436647203233933929063992220712960 [524287, 165247, 131071, 63463, 12241, 8191, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed95 : Closed := closeState [] 33554168 27120087666797537540367730088314625232732864940557923052360136752266730751644867352720062417832417045 51485790502798387129950463291428597421999188607592543950474624175051136403901271764534142512167649280 [33554167, 2096893, 1685503, 1566847, 165247, 63463, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed96 : Closed := closeState [closed94, closed95] 165248 33190154053824996818230167006129265410952673102258148282140335 63009247307520129360044477324898489831251532047145708206161920 [165247, 131071, 63463, 12241, 8191, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed97 : Closed := closeState [closed72, closed79, closed86, closed88, closed96] 131072 200851779783142791204864033877342798422680430520724420305 381301118969791642622267605810046050973394728209392599040 [131071, 63463, 12241, 8191, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed98 : Closed := closeState [] 97928 150062273415353694671733032062825096483110882800947427785 284882018878736541585643173994187848508625785401072680960 [97927, 63463, 8191, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed99 : Closed := closeState [] 262112 401656055502279986766699855678404820573331937073933963505 762509146846084800956785634567892383672626029971468451840 [262111, 63463, 12241, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed100 : Closed := closeState [] 783422 9360388822245182831620506807551565869366647620646000198209845317918509404473795 17770110067987790294605513595069886578698541955956271227635403579635368449802240 [783421, 524287, 262111, 144847, 63463, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed101 : Closed := closeState [] 6267368 58657606954530151860754389663128489566104408606608237534862916983729699983986997662495 111357799154037323821335497300662673064153406683655190340794719161831047519908480942080 [6267367, 524221, 144847, 63463, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed102 : Closed := closeState [closed100, closed101] 144848 221961972871564906635723697194890344341082255568625936385 421376834720889128498460526782024768000749813779251855360 [144847, 63463, 12241, 8191, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed103 : Closed := closeState [] 391712 25998821975384586161087580162151607037589955661844260651907955317585 49356930811113123621392419725289601978698835008098476879031136419840 [391711, 262111, 165247, 63463, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed104 : Closed := closeState [closed103] 165248 253222711765569781402676160295788278192374156771964418385 480722406826172861938815897559345167779934173943677583360 [165247, 63463, 12241, 8191, 823, 127, 11] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed105 : Closed := closeState [] 144848 3497502054292499671237157039454333144368880380199895 6639619858831607344296932541000012101360610957066240 [144847, 12241, 8191, 7933, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed106 : Closed := closeState [closed48, closed56, closed58, closed71, closed97, closed98, closed99, closed102, closed104, closed105] 12242 24146182208071272937907979036185306871173585785 45838533212965366068547253265492185610851450880 [12241, 8191, 7933, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed107 : Closed := closeState [closed106] 7934 240821163132220451988450395889165163735 457075974011461467706621436622714961920 [7933, 6121, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed108 : Closed := closeState [closed107] 3968 4959464841940741786066590572395 9410287065519000137828967383040 [3967, 3061, 823, 127, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed109 : Closed := closeState [closed108] 824 266768222521627862035 505553657683425361920 [823, 383, 127, 31, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed110 : Closed := closeState [] 3062 1505381014990707084967381645 2855062823276395672885002240 [3061, 991, 127, 103, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed111 : Closed := closeState [] 16382 773513790055217245029447521550916435 1468455141552257357743192020048936960 [16381, 7933, 823, 263, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed112 : Closed := closeState [] 1015424 105776983878763568591539611396436175738266477105 200810693187353725121112896293295927734441082880 [1015423, 131071, 16831, 8191, 823, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed113 : Closed := closeState [closed112] 16832 794762871645159724747611942813227185 1508792390587693556680100603190312960 [16831, 8191, 7933, 823, 127, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed114 : Closed := closeState [closed111, closed113] 264 222582611927921245 421805994729799680 [263, 127, 103, 31, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed115 : Closed := closeState [closed47, closed109, closed110, closed114] 104 6663950538245 12482421719040 [103, 31, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed116 : Closed := closeState [] 11904 33114593592615535 62865316522229760 [11903, 43, 13, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed117 : Closed := closeState [closed116] 44 2782037603345 5281024573440 [43, 31, 13, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed118 : Closed := closeState [] 44 89743148495 165032017920 [43, 13, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed119 : Closed := closeState [closed16, closed17, closed25, closed26, closed115, closed117, closed118] 14 2087049965 3750727680 [13, 11, 1291] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def closed120 : Closed := closeState [closed0, closed119] 6 2084965 2790720 [1291] (by decide +kernel)

theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (absent : ∀ q ∈ banned, q ∉ P) (present : ∀ q ∈ pins, q ∈ P) : False := by
  have root : Dead 6 2084965 2790720 [1291] := closed120.sound
  apply root C pins
  · refine ⟨present, by decide, absent, ?_⟩
    intro q hq small
    have pr := (C.hP q hq).1
    have nq2 := (C.hP q hq).2
    have nq3 : q ≠ 3 := fun h => absent 3 (by decide) (h ▸ hq)
    have lower := pr.two_le
    have nq4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ pr)
    have eq : q = 5 := by omega
    simp [eq,pins]
  · refine ⟨fun _ h => h, ?_⟩
    intro x hx q hq hd
    have prime := (C.hP q hq).1
    have h2 := (C.hP q hq).2
    have h3 : q ≠ 3 := fun h => absent 3 (by decide) (h ▸ hq)
    have two := Nat.prime_dvd_prime_iff_eq prime Nat.prime_two
    have three := Nat.prime_dvd_prime_iff_eq prime Nat.prime_three
    have five := Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)
    have sev := Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 17)
    have nin := Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 19)
    simp only [pins, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · change q ∣ 2 * (2 * (17 * 19)) at hd
      simp only [prime.dvd_mul, two, sev, nin] at hd
      tauto
    · change q ∣ 2 * (2 * 5) at hd
      simp only [prime.dvd_mul, two, five] at hd
      tauto
    · change q ∣ 2 * (3 * 3) at hd
      simp only [prime.dvd_mul, two, three] at hd
      tauto
    · change q ∣ 2 * 3 at hd
      simp only [prime.dvd_mul, two, three] at hd
      tauto
  · rfl
  · rfl
  · rfl

end ThreeSeven1291

namespace ThreeSeven1291

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

theorem residual_normalize {a k r b : ℕ} {Q : Finset ℕ}
    (hr : 0 < r) (hseed : r ∣ 2 ^ a + 1) (ha : k ≤ a)
    (E : (2 ^ a + 1) * 2 ^ k * ∏ q ∈ Q, (q + 1) =
      2 ^ a * (r * 3 ^ b) * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 3 ^ b) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, ?_⟩
  rw [ht, had, pow_add] at E
  apply Nat.eq_of_mul_eq_mul_left (show 0 < r * 2 ^ k by positivity)
  calc
    (r * 2 ^ k) * (t * ∏ q ∈ Q, (q + 1)) =
        (r * t) * 2 ^ k * ∏ q ∈ Q, (q + 1) := by ring
    _ = (2 ^ k * 2 ^ d) * (r * 3 ^ b) * ∏ q ∈ Q, q := E
    _ = (r * 2 ^ k) * ((2 ^ d * 3 ^ b) * ∏ q ∈ Q, q) := by ring

theorem residual_facts {a k r b : ℕ} {Q : Finset ℕ}
    (hr : 0 < r) (hseed : r ∣ 2 ^ a + 1) (ha : k ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 2 ^ k * ∏ q ∈ Q, (q + 1) =
      2 ^ a * (r * 3 ^ b) * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ (b + 1) ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, Et⟩ := residual_normalize hr hseed ha E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 3 ^ b → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | hthree
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow hthree)
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 3 ^ b) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact S6 c hc hc2 (by simp [hc2, hc3]) p hp
  · intro hd
    have hh : 3 ^ (b + 1) ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et, pow_succ] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ b * 3 ∣ 3 ^ b * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ b)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_three_pow)

private theorem excludes_1291 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (seven : n.factorization 3 = 7) (large : 128 ≤ padicValNat 2 n)
    (h1291 : 1291 ∣ n) (no10663 : ¬10663 ∣ n) : False := by
  classical
  have nn : n ≠ 0 := perfect.2.ne'
  have simple : ∀r ∈ n.primeFactors,r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2 ≤ n.factorization r := fun g => r3 ((kernel r).mp ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at E
  change (2^n.factorization 2+1)*(1+3^7)*(∏p ∈ P,(p+1)) = 2^(n.factorization 2+1)*3^7*∏p ∈ P,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have direct {q : ℕ} (pq:q.Prime) (d:q ∣ n) (n2:q ≠ 2) (n3:q ≠ 3) : q ∈ P := by
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pq,d,nn⟩⟩,by simpa using n3⟩
  have down {p q : ℕ} (pP:p ∈ P) (pq:q.Prime) (n2:q ≠ 2) (n3:q ≠ 3) (d:q ∣ p+1) : q ∈ P :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p1291 := direct (by norm_num) h1291 (by decide) (by decide)
  have p547 : 547 ∈ P := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p1291 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p1291 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  let core : Finset ℕ := {547,137,23}
  let Q := P \ core
  have sub : core ⊆ P := by simp [core,insert_subset_iff,p547,p137,p23]
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => hp q (mem_sdiff.mp hq).1
  have no3 : 3 ∉ Q := by
    intro f
    exact (mem_filter.mp (mem_sdiff.mp f).1).2 (mem_singleton_self 3)
  have ps := prod_sdiff (f := fun p : ℕ => p+1) sub
  have pp := prod_sdiff (f := fun p : ℕ => p) sub
  change (∏ p ∈ Q, (p+1)) * (∏ p ∈ core, (p+1)) = _ at ps
  change (∏ p ∈ Q, p) * (∏ p ∈ core, p) = _ at pp
  rw [← ps, ← pp] at E
  have shifts : (∏ p ∈ core, (p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ core, p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  let a := n.factorization 2
  have balance : (2^a+1)*256*(∏ p ∈ Q, (p+1)) = 2^(a+1)*243*(∏ p ∈ Q, p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  have ha : 128 ≤ a := by simpa only [a, Nat.factorization_def n Nat.prime_two] using large
  have half : (2^a+1)*128*(∏ p ∈ Q, (p+1)) = 2^a*243*(∏ p ∈ Q, p) := by
    rw [pow_succ] at balance
    nlinarith only [balance]
  obtain ⟨s1,s3,s6,led⟩ := residual_facts (r:=1) (b:=5) (k:=7) (by decide)
    (one_dvd (2^a+1)) (by omega) hQ no3 half
  have C : Ctx Q a := ⟨hQ,balance,s1,s3,s6,led,ha⟩
  apply forest_contradiction C
  · intro q hq hm
    have hQp := (mem_sdiff.mp hm).1
    have out := (mem_sdiff.mp hm).2
    simp only [banned, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact no3 hm
    · exact out (by decide)
    · exact out (by decide)
    · exact out (by decide)
    · exact no10663 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hQp).1))
  · intro q hq
    simp only [pins, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals apply mem_sdiff.mpr; exact ⟨by assumption,by decide⟩

end ThreeSeven1291

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  refine ⟨0, fun n perfect kernel seven large _ _ _ divides absent _ => ?_⟩
  exact (ThreeSeven1291.excludes_1291 perfect kernel seven (by omega) divides absent).elim
