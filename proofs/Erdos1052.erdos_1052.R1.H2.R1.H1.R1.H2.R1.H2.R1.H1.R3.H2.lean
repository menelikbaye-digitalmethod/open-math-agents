import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3

/-! The 3-divisible, 9-free exponent branch for the repeated odd component 625.
The forced prime 13 consumes its own seed valuation. Its successor forces 7.
The search starts with both primes. The binary component has already supplied
13, so 13 is excluded from both the successor candidates and the tail budget.
The divisibility, tail estimates and finite-search soundness adapt @Dolcruz's
PR 45761. The factor witnesses and complete subtree certificates are recalculated
for the five-prime starting set. The 141 subtree certificates cover 12,747 search states.

The window, divisibility, and path-tail lemmas below adapt the public proof by
@aroth01 (lefttosolve2/open-math-agents PR 35099) from odd core 25 to 625.
The underlying path and factor lemmas are those of @adammcarter.
-/
namespace Seed13Certificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && c != 313 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 625 * X.prod ≤ 626 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 4 == 0 then 0 else
  if (5 ^ 2 * succProd X) % 5 ^ 4 == 0 then 1 else
  if (5 ^ 3 * succProd X) % 5 ^ 4 == 0 then 2 else 3

/-- Least possible Mersenne prime at or above N, up to the end of the finite sieve. -/
def mersenneStart (N : ℕ) :=
  if N≤3 then 3 else
  if N≤7 then 7 else
  if N≤31 then 31 else
  if N≤127 then 127 else
  if N≤8191 then 8191 else
  if N≤131071 then 131071 else
  if N≤524287 then 524287 else
  if N≤2147483647 then 2147483647 else
  if N≤2305843009213693951 then 2305843009213693951 else
  N

theorem start_ge (N : ℕ) : N ≤ mersenneStart N := by
  unfold mersenneStart
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
theorem start_le {N q k : ℕ} (lb : N≤q) (prime : q.Prime) (eq : q+1=2^k) : mersenneStart N ≤ q := by
  by_cases large : 61≤k
  · have big := Nat.pow_le_pow_right (by decide : 0<2) large
    change 2305843009213693952≤2^k at big
    unfold mersenneStart
    split_ifs <;> omega
  have tab : ∀ i : Fin 61, i.val≤1 ∨ i.val∈([2, 3, 5, 7, 13, 17, 19, 31]:List ℕ) ∨
      ∃ d∈([3, 7, 23, 31, 47, 127, 223, 233, 431, 2351, 6361, 13367, 179951]:List ℕ), 1<d ∧ d<2^i.val-1 ∧ d∣2^i.val-1 := by decide
  rcases tab ⟨k,by omega⟩ with small|yes|⟨d,_,one,lt,dv⟩
  · change k≤1 at small
    have h := prime.two_le
    interval_cases k <;> norm_num at eq <;> omega
  · change k∈([2, 3, 5, 7, 13, 17, 19, 31]:List ℕ) at yes
    simp at yes
    rcases yes with h|h|h|h|h|h|h|h <;> subst k <;> norm_num at eq <;>
      unfold mersenneStart <;> split_ifs <;> omega
  · change d<2^k-1 at lt
    change d∣2^k-1 at dv
    have en : 2^k-1=q := by omega
    rw [en] at lt dv
    rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X) * (mersenneStart N+1) <
      2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (mersenneStart N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  closed13 : ∀ p ∈ P, (p+1)%13 ≠ 0
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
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

-- Section 3. Elementary lemmas.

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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h313 : c ≠ 313) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h13,h313⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

-- Section 5. The two contradictions.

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
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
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

theorem final_ineq {S Pi N F E : ℕ} (hN : 5≤N) (hF : 5≤F) (hPi : 0<Pi)
    (h : (2^128+1)*626*S*(N+1)^E*(F+1) < 2*2^128*625*Pi*(N-1)^E*(F-3)) :
    (1+1/(2:ℚ)^128)*(626/625)*((S:ℚ)/Pi)*(((N:ℚ)+1)/((N:ℚ)-1))^E*
      (((F:ℚ)+1)/((F:ℚ)-3)) < 2 := by
  have n1 : 1≤N := by omega
  have f3 : 3≤F := by omega
  have nbig : (1:ℚ)<N := by exact_mod_cast (by omega : 1<N)
  have fbig : (3:ℚ)<F := by exact_mod_cast (by omega : 3<F)
  have pp : (0:ℚ)<Pi := by exact_mod_cast hPi
  have cast := (Nat.cast_lt (α:=ℚ)).mpr h
  push_cast [Nat.cast_sub n1,Nat.cast_sub f3] at cast
  have eq : (1+1/(2:ℚ)^128)*(626/625)*((S:ℚ)/Pi)*(((N:ℚ)+1)/((N:ℚ)-1))^E*(((F:ℚ)+1)/((F:ℚ)-3)) =
      ((2^128+1)*626*S*((N:ℚ)+1)^E*((F:ℚ)+1))/(2^128*625*Pi*((N:ℚ)-1)^E*((F:ℚ)-3)) := by
    rw [div_pow]
    field_simp
  rw [eq,div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    refine mem_opens hcX (fun e => C.hc313 q hqP (e ▸ (hg q).1))
      (fun e => C.closed13 q hqP (Nat.mod_eq_zero_of_dvd (e ▸ (hg q).1)))
      fun x hx hcx => ?_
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
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3) := by
    refine tail_bound _ _ (mersenneStart N) rfl (by have := start_ge N; omega)
      (fun q hq => by
        obtain ⟨k,hk⟩ := hpow q hq
        have qr := hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact start_le (hQN q qr) (C.hP q (hQP q qr)).1 hk)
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
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ mersenneStart N := by exact_mod_cast hN5.trans (start_ge N)
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3)) := by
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
  have hfin := final_ineq hN5 (hN5.trans (start_ge N)) hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


end Seed13Certificate

namespace Seed13Certificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem least_shape {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) :
    ∃ d ∈ subProds (opens X), ∃ j < 4, ¬ 5 ^ 4 ∣ 5 ^ j * succProd X ∧
      ∃ i, 1 ≤ i ∧ p + 1 = 2 ^ i * (5 ^ j * d) := by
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hmin c hcP (by have := hc.two_le; omega)
    refine mem_opens hcX (fun e => C.hc313 p hp (e ▸ hcp))
      (fun e => C.closed13 p hp (Nat.mod_eq_zero_of_dvd (e ▸ hcp))) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  refine ⟨d, hmem, j, hjL, ?_, i, hi1, hpw⟩
  intro hbad
  have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
  have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
    (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
  rw [Finset.prod_singleton] at h4
  exact C.led (hbad.trans (h3.trans h4))

/-- A divisor suggested by the certificate can only remove a composite. -/
def composite (f : ℕ → ℕ) (p : ℕ) : Bool :=
  let d := f p
  decide (1 < d ∧ d < p ∧ p % d = 0)

theorem prime_passes {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) : composite f p = false := by
  simp only [composite, decide_eq_false_iff_not]
  rintro ⟨h1, h2, h3⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def powerCandidates (w N B : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let hi := (B / w).log2 + 1
  (List.range (hi - lo)).map fun k => 2 ^ (lo + k) * w - 1

theorem mem_powerCandidates {w N B i p : ℕ} (hw : 0 < w) (hi : 1 ≤ i)
    (hN : N ≤ p) (hB : p < B) (h : p + 1 = 2 ^ i * w) : p ∈ powerCandidates w N B := by
  have hlo : (N / w).log2 + 1 ≤ i := by
    by_cases hz : N / w = 0
    · simp [hz, hi]
    · have hh : N / w < 2 ^ i := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      have hlog := (Nat.log2_lt hz).mpr hh
      omega
  have hhi : i ≤ (B / w).log2 := by
    have hh : 2 ^ i ≤ B / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
    exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n := i); omega)).mpr hh
  apply List.mem_map.mpr
  refine ⟨i - ((N / w).log2 + 1), List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hlo]
  omega

end Seed13Certificate

/-! Soundness of a bounded-height certificate with unbounded prime tails. -/

namespace Seed13Certificate

def jump (X : List ℕ) (N : ℕ) : ℕ :=
  let a := 626 * succProd X
  max N (a / (1250 * X.prod - a) + 1)

theorem jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X [] N) : St P X [] (jump X N) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hlt => ?_⟩
  by_contra hpX
  have hn : N ≤ p := by by_contra! he; exact hpX (h.2.2.2 p hp he)
  have hu : ¬ upOk (p :: X) = true := fun he => up_kill C (incl h hp hpX) he
  simp only [upOk, decide_eq_true_eq, not_le, succProd, List.map_cons, List.prod_cons] at hu
  let a := 626 * succProd X
  let b := 1250 * X.prod
  have hb : a * (p + 1) < b * p := by
    dsimp [a, b, succProd]
    nlinarith only [hu]
  have hab : a ≤ b := by
    by_contra! he
    have := Nat.mul_le_mul_right p he.le
    nlinarith
  have he := Nat.sub_add_cancel hab
  have hprod := congrArg (· * p) he
  have hq : a < p * (b - a) := by nlinarith only [hb, hprod]
  have hb0 : 0 < b - a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq
  have hltp := (Nat.div_lt_iff_lt_mul hb0).mpr hq
  change p < max N (a / (b - a) + 1) at hlt
  omega

def cutoff (X : List ℕ) (N : ℕ) : ℕ :=
  let target := 2 ^ 128 * 1250 * X.prod
  let current := (2 ^ 128 + 1) * 626 * succProd X
  let t := (opens X).length + ledgerLeft X
  max 5 (max N ((2 * t + 4) * target / (target - current) + 1))

end Seed13Certificate

/-! Divisor witnesses for the least-prime calculation. The soundness check
verifies each returned divisor and does not assume that this table is complete. -/
namespace Seed13Certificate

def chooseDivisor (n product : ℕ) (alternatives : List ℕ) : ℕ :=
  let d := n.gcd product
  if d < n then d else (alternatives.find? (fun t => t < n && n % t == 0)).getD 1

private def factorBlock0to1 (n : ℕ) := chooseDivisor n 1025169781 [41, 47, 59, 71, 127]
private def factorBlock1to2 (n : ℕ) := chooseDivisor n 50514042977826006195385217 [53, 173, 233, 283, 293, 347, 367, 431, 941, 5521]
private def factorBlock2to3 (n : ℕ) := chooseDivisor n 67112934552319643 [13, 37, 53, 67, 191, 359, 683, 839]
private def factorBlock1to3 (key n : ℕ) := if key < 2 then factorBlock1to2 n else factorBlock2to3 n
private def factorBlock0to3 (key n : ℕ) := if key < 1 then factorBlock0to1 n else factorBlock1to3 key n
private def factorBlock3to4 (n : ℕ) := chooseDivisor n 47246138631219048481996477 [13, 47, 67, 223, 313, 593, 643, 1667, 2053, 12671]
private def factorBlock4to5 (n : ℕ) := chooseDivisor n 887249014717 [13, 47, 89, 907, 17989]
private def factorBlock3to5 (key n : ℕ) := if key < 4 then factorBlock3to4 n else factorBlock4to5 n
private def factorBlock5to6 (n : ℕ) := chooseDivisor n 12799323117774223199143 [13, 37, 41, 59, 67, 71, 139, 349, 4271, 11161]
private def factorBlock6to7 (n : ℕ) := chooseDivisor n 676133 [71, 89, 107]
private def factorBlock5to7 (key n : ℕ) := if key < 6 then factorBlock5to6 n else factorBlock6to7 n
private def factorBlock3to7 (key n : ℕ) := if key < 5 then factorBlock3to5 key n else factorBlock5to7 key n
private def factorBlock0to7 (key n : ℕ) := if key < 3 then factorBlock0to3 key n else factorBlock3to7 key n
private def factorBlock7to8 (n : ℕ) := chooseDivisor n 1308766803553215119 [61, 67, 71, 73, 101, 157, 1433, 2719]
private def factorBlock8to9 (n : ℕ) := chooseDivisor n 103727 [13, 79, 101]
private def factorBlock7to9 (key n : ℕ) := if key < 8 then factorBlock7to8 n else factorBlock8to9 n
private def factorBlock9to10 (n : ℕ) := chooseDivisor n 37827823189 [13, 53, 61, 479, 1879]
private def factorBlock10to11 (n : ℕ) := chooseDivisor n 4388056361617 [47, 71, 109, 139, 229, 379]
private def factorBlock9to11 (key n : ℕ) := if key < 10 then factorBlock9to10 n else factorBlock10to11 n
private def factorBlock7to11 (key n : ℕ) := if key < 9 then factorBlock7to9 key n else factorBlock9to11 key n
private def factorBlock11to12 (n : ℕ) := chooseDivisor n 137200567994552621 [13, 37, 43, 61, 1321, 7817, 10531]
private def factorBlock12to13 (n : ℕ) := chooseDivisor n 342191382916136588951707047587 [13, 37, 43, 53, 61, 311, 313, 353, 2473, 3733, 3907, 4129]
private def factorBlock11to13 (key n : ℕ) := if key < 12 then factorBlock11to12 n else factorBlock12to13 n
private def factorBlock13to14 (n : ℕ) := chooseDivisor n 43819006696072737840191 [13, 37, 41, 53, 79, 101, 439, 811, 1597, 9241]
private def factorBlock14to15 (n : ℕ) := chooseDivisor n 90675247 [13, 89, 109, 719]
private def factorBlock13to15 (key n : ℕ) := if key < 14 then factorBlock13to14 n else factorBlock14to15 n
private def factorBlock11to15 (key n : ℕ) := if key < 13 then factorBlock11to13 key n else factorBlock13to15 key n
private def factorBlock7to15 (key n : ℕ) := if key < 11 then factorBlock7to11 key n else factorBlock11to15 key n
private def factorBlock0to15 (key n : ℕ) := if key < 7 then factorBlock0to7 key n else factorBlock7to15 key n
private def factorBlock15to16 (n : ℕ) := chooseDivisor n 1210973573700310811 [53, 61, 71, 89, 151, 281, 1171, 1193]
private def factorBlock16to17 (n : ℕ) := chooseDivisor n 12036425741401 [43, 151, 347, 739, 7229]
private def factorBlock15to17 (key n : ℕ) := if key < 16 then factorBlock15to16 n else factorBlock16to17 n
private def factorBlock17to18 (n : ℕ) := chooseDivisor n 11459747 [13, 59, 67, 223]
private def factorBlock18to19 (n : ℕ) := chooseDivisor n 43073329 [13, 41, 211, 383]
private def factorBlock17to19 (key n : ℕ) := if key < 18 then factorBlock17to18 n else factorBlock18to19 n
private def factorBlock15to19 (key n : ℕ) := if key < 17 then factorBlock15to17 key n else factorBlock17to19 key n
private def factorBlock19to20 (n : ℕ) := chooseDivisor n 2347934969189207203 [13, 71, 137, 479, 701, 3779, 14633]
private def factorBlock20to21 (n : ℕ) := chooseDivisor n 13939 [53, 263]
private def factorBlock19to21 (key n : ℕ) := if key < 20 then factorBlock19to20 n else factorBlock20to21 n
private def factorBlock21to22 (n : ℕ) := chooseDivisor n 17609875907 [13, 59, 101, 103, 2207]
private def factorBlock22to23 (n : ℕ) := chooseDivisor n 72272352020361181 [13, 37, 41, 257, 1447, 2683, 3673]
private def factorBlock21to23 (key n : ℕ) := if key < 22 then factorBlock21to22 n else factorBlock22to23 n
private def factorBlock19to23 (key n : ℕ) := if key < 21 then factorBlock19to21 key n else factorBlock21to23 key n
private def factorBlock15to23 (key n : ℕ) := if key < 19 then factorBlock15to19 key n else factorBlock19to23 key n
private def factorBlock23to24 (n : ℕ) := chooseDivisor n 75688855979726141 [41, 43, 47, 151, 229, 4987, 5297]
private def factorBlock24to25 (n : ℕ) := chooseDivisor n 2409888857 [41, 47, 641, 1951]
private def factorBlock23to25 (key n : ℕ) := if key < 24 then factorBlock23to24 n else factorBlock24to25 n
private def factorBlock25to26 (n : ℕ) := chooseDivisor n 10863581941391803 [13, 37, 59, 101, 103, 109, 439, 769]
private def factorBlock26to27 (n : ℕ) := chooseDivisor n 285680161 [13, 67, 431, 761]
private def factorBlock25to27 (key n : ℕ) := if key < 26 then factorBlock25to26 n else factorBlock26to27 n
private def factorBlock23to27 (key n : ℕ) := if key < 25 then factorBlock23to25 key n else factorBlock25to27 key n
private def factorBlock27to28 (n : ℕ) := chooseDivisor n 748295338235329 [83, 89, 2153, 3931, 11969]
private def factorBlock28to29 (n : ℕ) := chooseDivisor n 2499422588143 [13, 43, 73, 223, 349, 787]
private def factorBlock27to29 (key n : ℕ) := if key < 28 then factorBlock27to28 n else factorBlock28to29 n
private def factorBlock29to30 (n : ℕ) := chooseDivisor n 4187491590097777 [13, 37, 41, 61, 353, 2371, 4159]
private def factorBlock30to31 (n : ℕ) := chooseDivisor n 72917 [13, 71, 79]
private def factorBlock29to31 (key n : ℕ) := if key < 30 then factorBlock29to30 n else factorBlock30to31 n
private def factorBlock27to31 (key n : ℕ) := if key < 29 then factorBlock27to29 key n else factorBlock29to31 key n
private def factorBlock23to31 (key n : ℕ) := if key < 27 then factorBlock23to27 key n else factorBlock27to31 key n
private def factorBlock15to31 (key n : ℕ) := if key < 23 then factorBlock15to23 key n else factorBlock23to31 key n
private def factorBlock0to31 (key n : ℕ) := if key < 15 then factorBlock0to15 key n else factorBlock15to31 key n
private def factorBlock31to32 (n : ℕ) := chooseDivisor n 889442650002825626773 [13, 71, 179, 347, 1039, 1873, 2351, 3391]
private def factorBlock32to33 (n : ℕ) := chooseDivisor n 199908350273 [107, 193, 1663, 5821]
private def factorBlock31to33 (key n : ℕ) := if key < 32 then factorBlock31to32 n else factorBlock32to33 n
private def factorBlock33to34 (n : ℕ) := chooseDivisor n 1347193690693 [37, 53, 101, 131, 137, 379]
private def factorBlock34to35 (n : ℕ) := chooseDivisor n 159805381991496817515656722811 [13, 41, 47, 79, 89, 193, 467, 499, 997, 1187, 3907, 4363]
private def factorBlock33to35 (key n : ℕ) := if key < 34 then factorBlock33to34 n else factorBlock34to35 n
private def factorBlock31to35 (key n : ℕ) := if key < 33 then factorBlock31to33 key n else factorBlock33to35 key n
private def factorBlock35to36 (n : ℕ) := chooseDivisor n 10067215038783487 [13, 43, 79, 1789, 6451, 19753]
private def factorBlock36to37 (n : ℕ) := chooseDivisor n 52988755479881 [13, 41, 43, 59, 61, 569, 1129]
private def factorBlock35to37 (key n : ℕ) := if key < 36 then factorBlock35to36 n else factorBlock36to37 n
private def factorBlock37to38 (n : ℕ) := chooseDivisor n 10306907 [13, 769, 1031]
private def factorBlock38to39 (n : ℕ) := chooseDivisor n 5676485981873447 [13, 61, 113, 211, 281, 347, 3079]
private def factorBlock37to39 (key n : ℕ) := if key < 38 then factorBlock37to38 n else factorBlock38to39 n
private def factorBlock35to39 (key n : ℕ) := if key < 37 then factorBlock35to37 key n else factorBlock37to39 key n
private def factorBlock31to39 (key n : ℕ) := if key < 35 then factorBlock31to35 key n else factorBlock35to39 key n
private def factorBlock39to40 (n : ℕ) := chooseDivisor n 23574707 [13, 43, 181, 233]
private def factorBlock40to41 (n : ℕ) := chooseDivisor n 900896332330936013 [41, 47, 61, 79, 193, 311, 467, 3461]
private def factorBlock39to41 (key n : ℕ) := if key < 40 then factorBlock39to40 n else factorBlock40to41 n
private def factorBlock41to42 (n : ℕ) := chooseDivisor n 7955979239 [13, 43, 157, 269, 337]
private def factorBlock42to43 (n : ℕ) := chooseDivisor n 84974366526751 [13, 37, 53, 97, 101, 313, 1087]
private def factorBlock41to43 (key n : ℕ) := if key < 42 then factorBlock41to42 n else factorBlock42to43 n
private def factorBlock39to43 (key n : ℕ) := if key < 41 then factorBlock39to41 key n else factorBlock41to43 key n
private def factorBlock43to44 (n : ℕ) := chooseDivisor n 7185071594779 [13, 163, 1103, 1373, 2239]
private def factorBlock44to45 (n : ℕ) := chooseDivisor n 4343728469873 [13, 53, 101, 139, 167, 2689]
private def factorBlock43to45 (key n : ℕ) := if key < 44 then factorBlock43to44 n else factorBlock44to45 n
private def factorBlock45to46 (n : ℕ) := chooseDivisor n 7939526933 [13, 37, 71, 83, 2801]
private def factorBlock46to47 (n : ℕ) := chooseDivisor n 71599121786569 [13, 37, 47, 109, 167, 257, 677]
private def factorBlock45to47 (key n : ℕ) := if key < 46 then factorBlock45to46 n else factorBlock46to47 n
private def factorBlock43to47 (key n : ℕ) := if key < 45 then factorBlock43to45 key n else factorBlock45to47 key n
private def factorBlock39to47 (key n : ℕ) := if key < 43 then factorBlock39to43 key n else factorBlock43to47 key n
private def factorBlock31to47 (key n : ℕ) := if key < 39 then factorBlock31to39 key n else factorBlock39to47 key n
private def factorBlock47to48 (n : ℕ) := chooseDivisor n 12897079 [13, 71, 89, 157]
private def factorBlock48to49 (n : ℕ) := chooseDivisor n 102453438759061 [13, 37, 109, 419, 743, 6277]
private def factorBlock47to49 (key n : ℕ) := if key < 48 then factorBlock47to48 n else factorBlock48to49 n
private def factorBlock49to50 (n : ℕ) := chooseDivisor n 6903704778520493 [37, 83, 167, 239, 263, 331, 647]
private def factorBlock50to51 (n : ℕ) := chooseDivisor n 39156472783916034469 [13, 59, 433, 953, 2687, 3187, 14447]
private def factorBlock49to51 (key n : ℕ) := if key < 50 then factorBlock49to50 n else factorBlock50to51 n
private def factorBlock47to51 (key n : ℕ) := if key < 49 then factorBlock47to49 key n else factorBlock49to51 key n
private def factorBlock51to52 (n : ℕ) := chooseDivisor n 31512791439694100398683829 [37, 41, 43, 47, 157, 191, 211, 233, 1021, 2341, 2917]
private def factorBlock52to53 (n : ℕ) := chooseDivisor n 2237927423 [83, 1871, 14411]
private def factorBlock51to53 (key n : ℕ) := if key < 52 then factorBlock51to52 n else factorBlock52to53 n
private def factorBlock53to54 (n : ℕ) := chooseDivisor n 23718924252326359667 [13, 47, 59, 61, 227, 661, 4943, 14543]
private def factorBlock54to55 (n : ℕ) := chooseDivisor n 74175208697887349 [13, 41, 67, 71, 137, 367, 401, 1451]
private def factorBlock53to55 (key n : ℕ) := if key < 54 then factorBlock53to54 n else factorBlock54to55 n
private def factorBlock51to55 (key n : ℕ) := if key < 53 then factorBlock51to53 key n else factorBlock53to55 key n
private def factorBlock47to55 (key n : ℕ) := if key < 51 then factorBlock47to51 key n else factorBlock51to55 key n
private def factorBlock55to56 (n : ℕ) := chooseDivisor n 46691047 [13, 61, 97, 607]
private def factorBlock56to57 (n : ℕ) := chooseDivisor n 7548298410005373397 [13, 73, 263, 271, 967, 6199, 18617]
private def factorBlock55to57 (key n : ℕ) := if key < 56 then factorBlock55to56 n else factorBlock56to57 n
private def factorBlock57to58 (n : ℕ) := chooseDivisor n 481098924476824866277 [13, 41, 43, 47, 83, 181, 193, 239, 577, 1117]
private def factorBlock58to59 (n : ℕ) := chooseDivisor n 197827747 [13, 41, 47, 53, 149]
private def factorBlock57to59 (key n : ℕ) := if key < 58 then factorBlock57to58 n else factorBlock58to59 n
private def factorBlock55to59 (key n : ℕ) := if key < 57 then factorBlock55to57 key n else factorBlock57to59 key n
private def factorBlock59to60 (n : ℕ) := chooseDivisor n 454397963291257399231 [61, 113, 139, 167, 523, 743, 1459, 5009]
private def factorBlock60to61 (n : ℕ) := chooseDivisor n 1014616178992038233 [13, 37, 241, 271, 311, 383, 397, 683]
private def factorBlock59to61 (key n : ℕ) := if key < 60 then factorBlock59to60 n else factorBlock60to61 n
private def factorBlock61to62 (n : ℕ) := chooseDivisor n 170357530381811135622965173 [13, 37, 41, 47, 83, 137, 139, 191, 227, 313, 2131, 4021]
private def factorBlock62to63 (n : ℕ) := chooseDivisor n 23969781809521649 [67, 103, 317, 347, 3259, 9689]
private def factorBlock61to63 (key n : ℕ) := if key < 62 then factorBlock61to62 n else factorBlock62to63 n
private def factorBlock59to63 (key n : ℕ) := if key < 61 then factorBlock59to61 key n else factorBlock61to63 key n
private def factorBlock55to63 (key n : ℕ) := if key < 59 then factorBlock55to59 key n else factorBlock59to63 key n
private def factorBlock47to63 (key n : ℕ) := if key < 55 then factorBlock47to55 key n else factorBlock55to63 key n
private def factorBlock31to63 (key n : ℕ) := if key < 47 then factorBlock31to47 key n else factorBlock47to63 key n
private def factorBlock0to63 (key n : ℕ) := if key < 31 then factorBlock0to31 key n else factorBlock31to63 key n
private def factorBlock63to64 (n : ℕ) := chooseDivisor n 26103516331045751 [13, 53, 181, 1789, 8753, 13367]
private def factorBlock64to65 (n : ℕ) := chooseDivisor n 52193947 [13, 997, 4027]
private def factorBlock63to65 (key n : ℕ) := if key < 64 then factorBlock63to64 n else factorBlock64to65 n
private def factorBlock65to66 (n : ℕ) := chooseDivisor n 8293378154934533 [41, 61, 79, 83, 181, 601, 4649]
private def factorBlock66to67 (n : ℕ) := chooseDivisor n 12901729400619841279511 [13, 37, 41, 53, 71, 97, 157, 307, 4159, 8941]
private def factorBlock65to67 (key n : ℕ) := if key < 66 then factorBlock65to66 n else factorBlock66to67 n
private def factorBlock63to67 (key n : ℕ) := if key < 65 then factorBlock63to65 key n else factorBlock65to67 key n
private def factorBlock67to68 (n : ℕ) := chooseDivisor n 40468640716393 [37, 41, 43, 61, 103, 293, 337]
private def factorBlock68to69 (n : ℕ) := chooseDivisor n 537862559 [13, 41, 61, 71, 233]
private def factorBlock67to69 (key n : ℕ) := if key < 68 then factorBlock67to68 n else factorBlock68to69 n
private def factorBlock69to70 (n : ℕ) := chooseDivisor n 2390075969047359481837 [13, 43, 53, 103, 139, 293, 743, 3767, 6871]
private def factorBlock70to71 (n : ℕ) := chooseDivisor n 10935424304810264053456259 [13, 37, 41, 59, 61, 79, 163, 563, 757, 4507, 6229]
private def factorBlock69to71 (key n : ℕ) := if key < 70 then factorBlock69to70 n else factorBlock70to71 n
private def factorBlock67to71 (key n : ℕ) := if key < 69 then factorBlock67to69 key n else factorBlock69to71 key n
private def factorBlock63to71 (key n : ℕ) := if key < 67 then factorBlock63to67 key n else factorBlock67to71 key n
private def factorBlock71to72 (n : ℕ) := chooseDivisor n 159075260305777829 [13, 37, 43, 53, 101, 331, 1483, 2927]
private def factorBlock72to73 (n : ℕ) := chooseDivisor n 409095734260864547 [13, 41, 59, 67, 149, 317, 1553, 2647]
private def factorBlock71to73 (key n : ℕ) := if key < 72 then factorBlock71to72 n else factorBlock72to73 n
private def factorBlock73to74 (n : ℕ) := chooseDivisor n 535670759188263403 [89, 151, 1009, 2161, 3251, 5623]
private def factorBlock74to75 (n : ℕ) := chooseDivisor n 148507853 [13, 43, 149, 1783]
private def factorBlock73to75 (key n : ℕ) := if key < 74 then factorBlock73to74 n else factorBlock74to75 n
private def factorBlock71to75 (key n : ℕ) := if key < 73 then factorBlock71to73 key n else factorBlock73to75 key n
private def factorBlock75to76 (n : ℕ) := chooseDivisor n 209675581659583 [13, 41, 71, 263, 1193, 17659]
private def factorBlock76to77 (n : ℕ) := chooseDivisor n 71044206793254825323 [37, 43, 151, 163, 347, 449, 1249, 9323]
private def factorBlock75to77 (key n : ℕ) := if key < 76 then factorBlock75to76 n else factorBlock76to77 n
private def factorBlock77to78 (n : ℕ) := chooseDivisor n 9853585627189993 [13, 37, 47, 53, 83, 103, 373, 2579]
private def factorBlock78to79 (n : ℕ) := chooseDivisor n 9210834027359571139 [13, 47, 59, 67, 97, 257, 367, 523, 797]
private def factorBlock77to79 (key n : ℕ) := if key < 78 then factorBlock77to78 n else factorBlock78to79 n
private def factorBlock75to79 (key n : ℕ) := if key < 77 then factorBlock75to77 key n else factorBlock77to79 key n
private def factorBlock71to79 (key n : ℕ) := if key < 75 then factorBlock71to75 key n else factorBlock75to79 key n
private def factorBlock63to79 (key n : ℕ) := if key < 71 then factorBlock63to71 key n else factorBlock71to79 key n
private def factorBlock79to80 (n : ℕ) := chooseDivisor n 1013641603 [13, 37, 857, 2459]
private def factorBlock80to81 (n : ℕ) := chooseDivisor n 1267083350100808532643899004955979 [13, 41, 61, 83, 97, 523, 991, 3919, 4111, 5323, 7823, 13921]
private def factorBlock79to81 (key n : ℕ) := if key < 80 then factorBlock79to80 n else factorBlock80to81 n
private def factorBlock81to82 (n : ℕ) := chooseDivisor n 228463095757 [13, 47, 211, 859, 2063]
private def factorBlock82to83 (n : ℕ) := chooseDivisor n 1745505166376698051 [13, 43, 53, 83, 113, 1259, 2039, 2447]
private def factorBlock81to83 (key n : ℕ) := if key < 82 then factorBlock81to82 n else factorBlock82to83 n
private def factorBlock79to83 (key n : ℕ) := if key < 81 then factorBlock79to81 key n else factorBlock81to83 key n
private def factorBlock83to84 (n : ℕ) := chooseDivisor n 1 []
private def factorBlock84to85 (n : ℕ) := chooseDivisor n 797087936011 [41, 79, 157, 367, 4271]
private def factorBlock83to85 (key n : ℕ) := if key < 84 then factorBlock83to84 n else factorBlock84to85 n
private def factorBlock85to86 (n : ℕ) := chooseDivisor n 5763942107365513174092821 [13, 59, 79, 397, 421, 457, 619, 1033, 1289, 1511]
private def factorBlock86to87 (n : ℕ) := chooseDivisor n 26300304184448489 [13, 73, 173, 241, 439, 1021, 1483]
private def factorBlock85to87 (key n : ℕ) := if key < 86 then factorBlock85to86 n else factorBlock86to87 n
private def factorBlock83to87 (key n : ℕ) := if key < 85 then factorBlock83to85 key n else factorBlock85to87 key n
private def factorBlock79to87 (key n : ℕ) := if key < 83 then factorBlock79to83 key n else factorBlock83to87 key n
private def factorBlock87to88 (n : ℕ) := chooseDivisor n 18469301 [59, 71, 4409]
private def factorBlock88to89 (n : ℕ) := chooseDivisor n 133758974281 [37, 47, 59, 83, 113, 139]
private def factorBlock87to89 (key n : ℕ) := if key < 88 then factorBlock87to88 n else factorBlock88to89 n
private def factorBlock89to90 (n : ℕ) := chooseDivisor n 61069 [173, 353]
private def factorBlock90to91 (n : ℕ) := chooseDivisor n 24671290033 [13, 43, 137, 277, 1163]
private def factorBlock89to91 (key n : ℕ) := if key < 90 then factorBlock89to90 n else factorBlock90to91 n
private def factorBlock87to91 (key n : ℕ) := if key < 89 then factorBlock87to89 key n else factorBlock89to91 key n
private def factorBlock91to92 (n : ℕ) := chooseDivisor n 202917384707569679797 [13, 37, 41, 47, 197, 239, 1051, 1423, 3109]
private def factorBlock92to93 (n : ℕ) := chooseDivisor n 112307 [13, 53, 163]
private def factorBlock91to93 (key n : ℕ) := if key < 92 then factorBlock91to92 n else factorBlock92to93 n
private def factorBlock93to94 (n : ℕ) := chooseDivisor n 1790147945907703 [47, 149, 193, 197, 1013, 6637]
private def factorBlock94to95 (n : ℕ) := chooseDivisor n 1747186879023015698398840333 [13, 41, 43, 61, 113, 151, 277, 1171, 1291, 11987, 14591]
private def factorBlock93to95 (key n : ℕ) := if key < 94 then factorBlock93to94 n else factorBlock94to95 n
private def factorBlock91to95 (key n : ℕ) := if key < 93 then factorBlock91to93 key n else factorBlock93to95 key n
private def factorBlock87to95 (key n : ℕ) := if key < 91 then factorBlock87to91 key n else factorBlock91to95 key n
private def factorBlock79to95 (key n : ℕ) := if key < 87 then factorBlock79to87 key n else factorBlock87to95 key n
private def factorBlock63to95 (key n : ℕ) := if key < 79 then factorBlock63to79 key n else factorBlock79to95 key n
private def factorBlock95to96 (n : ℕ) := chooseDivisor n 51555164980943 [13, 593, 1303, 1447, 3547]
private def factorBlock96to97 (n : ℕ) := chooseDivisor n 103917225470151739061853581 [41, 59, 61, 67, 83, 149, 167, 433, 449, 1327, 19727]
private def factorBlock95to97 (key n : ℕ) := if key < 96 then factorBlock95to96 n else factorBlock96to97 n
private def factorBlock97to98 (n : ℕ) := chooseDivisor n 835248246292027 [41, 59, 107, 487, 1031, 6427]
private def factorBlock98to99 (n : ℕ) := chooseDivisor n 7134569 [13, 79, 6947]
private def factorBlock97to99 (key n : ℕ) := if key < 98 then factorBlock97to98 n else factorBlock98to99 n
private def factorBlock95to99 (key n : ℕ) := if key < 97 then factorBlock95to97 key n else factorBlock97to99 key n
private def factorBlock99to100 (n : ℕ) := chooseDivisor n 263204569 [37, 61, 277, 421]
private def factorBlock100to101 (n : ℕ) := chooseDivisor n 1190197733 [41, 53, 421, 1301]
private def factorBlock99to101 (key n : ℕ) := if key < 100 then factorBlock99to100 n else factorBlock100to101 n
private def factorBlock101to102 (n : ℕ) := chooseDivisor n 597567841564369 [13, 41, 59, 293, 313, 383, 541]
private def factorBlock102to103 (n : ℕ) := chooseDivisor n 1284984542893131392663 [13, 41, 47, 59, 83, 197, 239, 449, 467, 1061]
private def factorBlock101to103 (key n : ℕ) := if key < 102 then factorBlock101to102 n else factorBlock102to103 n
private def factorBlock99to103 (key n : ℕ) := if key < 101 then factorBlock99to101 key n else factorBlock101to103 key n
private def factorBlock95to103 (key n : ℕ) := if key < 99 then factorBlock95to99 key n else factorBlock99to103 key n
private def factorBlock103to104 (n : ℕ) := chooseDivisor n 119244598901313529041329737 [13, 37, 67, 79, 101, 163, 211, 239, 1553, 3541, 10259]
private def factorBlock104to105 (n : ℕ) := chooseDivisor n 1809663218050859249 [13, 37, 43, 47, 53, 59, 73, 107, 199, 383]
private def factorBlock103to105 (key n : ℕ) := if key < 104 then factorBlock103to104 n else factorBlock104to105 n
private def factorBlock105to106 (n : ℕ) := chooseDivisor n 44773726215907 [13, 41, 83, 107, 1307, 7237]
private def factorBlock106to107 (n : ℕ) := chooseDivisor n 54395546970315421 [13, 37, 101, 139, 223, 2017, 17909]
private def factorBlock105to107 (key n : ℕ) := if key < 106 then factorBlock105to106 n else factorBlock106to107 n
private def factorBlock103to107 (key n : ℕ) := if key < 105 then factorBlock103to105 key n else factorBlock105to107 key n
private def factorBlock107to108 (n : ℕ) := chooseDivisor n 4202636810325187 [13, 53, 59, 61, 311, 317, 17191]
private def factorBlock108to109 (n : ℕ) := chooseDivisor n 38541774558618007973413 [13, 37, 47, 53, 59, 67, 71, 73, 317, 953, 5197]
private def factorBlock107to109 (key n : ℕ) := if key < 108 then factorBlock107to108 n else factorBlock108to109 n
private def factorBlock109to110 (n : ℕ) := chooseDivisor n 30334269208589 [113, 199, 223, 761, 7949]
private def factorBlock110to111 (n : ℕ) := chooseDivisor n 4640077628303 [13, 251, 317, 619, 7247]
private def factorBlock109to111 (key n : ℕ) := if key < 110 then factorBlock109to110 n else factorBlock110to111 n
private def factorBlock107to111 (key n : ℕ) := if key < 109 then factorBlock107to109 key n else factorBlock109to111 key n
private def factorBlock103to111 (key n : ℕ) := if key < 107 then factorBlock103to107 key n else factorBlock107to111 key n
private def factorBlock95to111 (key n : ℕ) := if key < 103 then factorBlock95to103 key n else factorBlock103to111 key n
private def factorBlock111to112 (n : ℕ) := chooseDivisor n 246891047 [13, 37, 47, 67, 163]
private def factorBlock112to113 (n : ℕ) := chooseDivisor n 90479 [173, 523]
private def factorBlock111to113 (key n : ℕ) := if key < 112 then factorBlock111to112 n else factorBlock112to113 n
private def factorBlock113to114 (n : ℕ) := chooseDivisor n 132952615236731 [41, 53, 67, 103, 149, 157, 379]
private def factorBlock114to115 (n : ℕ) := chooseDivisor n 972542335267028721424633 [37, 41, 61, 67, 79, 83, 89, 163, 191, 683, 12641]
private def factorBlock113to115 (key n : ℕ) := if key < 114 then factorBlock113to114 n else factorBlock114to115 n
private def factorBlock111to115 (key n : ℕ) := if key < 113 then factorBlock111to113 key n else factorBlock113to115 key n
private def factorBlock115to116 (n : ℕ) := chooseDivisor n 3529350298371567355280005567 [13, 47, 53, 67, 233, 283, 353, 587, 2333, 3271, 15601]
private def factorBlock116to117 (n : ℕ) := chooseDivisor n 51801999201961439 [53, 61, 101, 163, 347, 809, 3467]
private def factorBlock115to117 (key n : ℕ) := if key < 116 then factorBlock115to116 n else factorBlock116to117 n
private def factorBlock117to118 (n : ℕ) := chooseDivisor n 108650380021044924907 [13, 37, 67, 89, 131, 151, 179, 1187, 9013]
private def factorBlock118to119 (n : ℕ) := chooseDivisor n 15192119125492034408393738085401359607757361 [13, 41, 47, 59, 67, 73, 83, 113, 139, 181, 193, 211, 659, 1531, 1583, 3209, 5261, 8111]
private def factorBlock117to119 (key n : ℕ) := if key < 118 then factorBlock117to118 n else factorBlock118to119 n
private def factorBlock115to119 (key n : ℕ) := if key < 117 then factorBlock115to117 key n else factorBlock117to119 key n
private def factorBlock111to119 (key n : ℕ) := if key < 115 then factorBlock111to115 key n else factorBlock115to119 key n
private def factorBlock119to120 (n : ℕ) := chooseDivisor n 149008420705583 [59, 79, 107, 167, 541, 3307]
private def factorBlock120to121 (n : ℕ) := chooseDivisor n 84524217093492558662839 [13, 41, 53, 107, 317, 587, 1567, 7151, 13411]
private def factorBlock119to121 (key n : ℕ) := if key < 120 then factorBlock119to120 n else factorBlock120to121 n
private def factorBlock121to122 (n : ℕ) := chooseDivisor n 64742741176982948417 [13, 37, 103, 113, 991, 1013, 1213, 9497]
private def factorBlock122to123 (n : ℕ) := chooseDivisor n 3015206784490261290007 [13, 41, 43, 109, 181, 587, 823, 3079, 4483]
private def factorBlock121to123 (key n : ℕ) := if key < 122 then factorBlock121to122 n else factorBlock122to123 n
private def factorBlock119to123 (key n : ℕ) := if key < 121 then factorBlock119to121 key n else factorBlock121to123 key n
private def factorBlock123to124 (n : ℕ) := chooseDivisor n 49640888241470742749 [13, 59, 347, 827, 5059, 5879, 7583]
private def factorBlock124to125 (n : ℕ) := chooseDivisor n 12011260078836292109222736841656206437745857 [13, 41, 47, 53, 107, 139, 173, 179, 233, 421, 547, 821, 839, 2503, 2609, 4283, 19001]
private def factorBlock123to125 (key n : ℕ) := if key < 124 then factorBlock123to124 n else factorBlock124to125 n
private def factorBlock125to126 (n : ℕ) := chooseDivisor n 84412556651799842842998562482085063 [13, 41, 67, 79, 101, 107, 139, 163, 181, 191, 241, 599, 1259, 1381, 14083]
private def factorBlock126to127 (n : ℕ) := chooseDivisor n 179095069566836088260673417912773077194706030024824635808978812598866739818521445097457063496302271381916986376775427466002218926883615163289750102406292441135270885651441807989439733089222980093584985227056429837715538062708693594985842187 [13, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 107, 109, 113, 131, 137, 149, 151, 157, 167, 181, 193, 197, 223, 233, 241, 251, 257, 277, 311, 313, 331, 337, 347, 349, 353, 367, 373, 383, 389, 419, 431, 487, 523, 569, 571, 613, 619, 647, 677, 701, 773, 857, 877, 883, 887, 991, 1109, 1193, 1217, 1453, 1483, 1489, 1549, 1637, 1699, 2089, 2203, 2267, 2729, 2731, 2819, 2833, 2917, 3079, 3931, 4093, 4253, 4421, 5147, 5399, 6079, 6899, 11783, 11959]
private def factorBlock125to127 (key n : ℕ) := if key < 126 then factorBlock125to126 n else factorBlock126to127 n
private def factorBlock123to127 (key n : ℕ) := if key < 125 then factorBlock123to125 key n else factorBlock125to127 key n
private def factorBlock119to127 (key n : ℕ) := if key < 123 then factorBlock119to123 key n else factorBlock123to127 key n
private def factorBlock111to127 (key n : ℕ) := if key < 119 then factorBlock111to119 key n else factorBlock119to127 key n
private def factorBlock95to127 (key n : ℕ) := if key < 111 then factorBlock95to111 key n else factorBlock111to127 key n
private def factorBlock63to127 (key n : ℕ) := if key < 95 then factorBlock63to95 key n else factorBlock95to127 key n
private def factorBlock0to127 (key n : ℕ) := if key < 63 then factorBlock0to63 key n else factorBlock63to127 key n

def suggestedDivisor (n : ℕ) : ℕ :=
  if n % 3 = 0 then 3 else
  if n % 5 = 0 then 5 else
  if n % 7 = 0 then 7 else
  if n % 11 = 0 then 11 else
  if n % 17 = 0 then 17 else
  if n % 19 = 0 then 19 else
  if n % 23 = 0 then 23 else
  if n % 29 = 0 then 29 else
  if n % 31 = 0 then 31 else
  let key := n%127
  factorBlock0to127 key n

end Seed13Certificate

/-! A search state retains the prime-product and the list of unused factors. -/

namespace Seed13Certificate

def downward (X : List ℕ) : Prop :=
  ∀ x ∈ X, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ x + 1 → c ∈ X

theorem down_cons {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hx : downward X) (hp : p ∈ P) (hmin : ∀ q ∈ P, q < p → q ∈ X) : downward (p :: X) := by
  intro x hxm c hc hc2 hc5 hd
  rw [List.mem_cons] at hxm
  apply List.mem_cons_of_mem
  rcases hxm with rfl | hg
  · have hcP := C.s1 c hc hc2 hc5 x hp hd
    have hcp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2
      (C.hP x hp).1 (C.hP x hp).2 hd
    exact hmin c hcP (by have := hc.two_le; omega)
  · exact hx x hg c hc hc2 hc5 hd

theorem opens_cons {X : List ℕ} {p : ℕ}
    (hdown : downward X) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpin : p ∉ X) (h313 : 313 ∈ X) (h13 : 13 ∈ X) :
    opens (p :: X) = p :: (opens X).filter (fun c => (p + 1) % c != 0) := by
  have hp13 : p ≠ 13 := fun e => hpin (e.symm ▸ h13)
  have hp313 : p ≠ 313 := fun e => hpin (e.symm ▸ h313)
  have hself : (p + 1) % p ≠ 0 := by
    rw [Nat.add_mod_left]
    have := hp.two_le
    simpa [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hrest : X.all (fun x => (x + 1) % p != 0) = true := by
    rw [List.all_eq_true]
    intro x hx
    exact bne_iff_ne.mpr fun he => hpin (hdown x hx p hp hp2 hp5 (Nat.dvd_of_mod_eq_zero he))
  simp [opens, List.filter_filter, hp13, hp313, hself, hrest, hp.ne_one,
    Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

structure Totals where
  num : ℕ
  den : ℕ
  free : List ℕ

def totals (X : List ℕ) : Totals := ⟨succProd X, X.prod, opens X⟩

def Totals.add (r : Totals) (p : ℕ) : Totals :=
  ⟨(p + 1) * r.num, p * r.den, p :: r.free.filter (fun c => (p + 1) % c != 0)⟩

def Totals.ledger (r : Totals) : ℕ :=
  if (5 * r.num) % 625 == 0 then 0 else
  if (25 * r.num) % 625 == 0 then 1 else
  if (125 * r.num) % 625 == 0 then 2 else 3

def tooLarge (r : Totals) : Bool := 1250 * r.den ≤ 626 * r.num

def smallTail (r : Totals) (t n : ℕ) : Bool :=
  5 ≤ n && ((2^128+1) * 626 * r.num) * (n+1)^t*(mersenneStart n+1)
    < (2^128 * 1250 * r.den) * (n-1)^t * (mersenneStart n-3)

def nextThreshold (r : Totals) (N : ℕ) : ℕ :=
  max N (626 * r.num / (1250 * r.den - 626 * r.num) + 1)

def lastThreshold (r : Totals) (t N : ℕ) : ℕ :=
  let a := 2^128 * 1250 * r.den
  max 5 (max N ((2*t+4) * a / (a - (2^128+1)*626*r.num) + 1))

theorem smallTail_eq (X : List ℕ) (n : ℕ) :
    smallTail (totals X) ((totals X).free.length + (totals X).ledger) n = lowOk X n := by
  simp only [lowOk, smallTail, totals, Totals.ledger, ledgerLeft]
  rfl

theorem tooLarge_eq (X : List ℕ) : tooLarge (totals X) = upOk X := rfl
theorem nextThreshold_eq (X : List ℕ) (N : ℕ) : nextThreshold (totals X) N = jump X N := rfl

theorem lastThreshold_eq (X : List ℕ) (N : ℕ) :
    lastThreshold (totals X) ((totals X).free.length + (totals X).ledger) N = cutoff X N := rfl

theorem totals_cons {X : List ℕ} {p : ℕ} (hdown : downward X)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpin : p ∉ X) (h313 : 313 ∈ X) (h13 : 13 ∈ X) :
    totals (p :: X) = (totals X).add p := by
  simp [totals, Totals.add, List.prod_cons, succProd, opens_cons hdown hp hp2 hp5 hpin h313 h13]

def possibilities (r : Totals) (N B : ℕ) : List ℕ :=
  (subProds r.free).flatMap fun d =>
    if 2 * d > B then [] else
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 ∧ p ≠ 7 ∧ p ≠ 13 ∧ (p+1)%13 ≠ 0) &&
          !composite suggestedDivisor p

theorem least_mem_possibilities {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N B p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) (hN : N ≤ p) (hB : p < B) (hp5 : p ≠ 5)
    (hc : 79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X ∧ 7 ∈ X ∧ 13 ∈ X) :
    p ∈ possibilities (totals X) N B := by
  obtain ⟨d, hd, j, hj, hledger, i, hi, h⟩ := least_shape C hXP hXn hp hpX hmin
  have hj' : j ≤ (totals X).ledger := by
    change j ≤ ledgerLeft X
    unfold ledgerLeft
    split_ifs with h1 h2 h3
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 1 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 2 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 3 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)))
    · omega
  have hdB : ¬ 2 * d > B := by
    have hi2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hj1 : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul hi2 (Nat.le_mul_of_pos_left d (by omega : 0 < 5 ^ j))
    omega
  have hn79 : p ≠ 79 := fun e => hpX (e.symm ▸ hc.1)
  have hn157 : p ≠ 157 := fun e => hpX (e.symm ▸ hc.2.1)
  have hn313 : p ≠ 313 := fun e => hpX (e.symm ▸ hc.2.2.1)
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, ?_⟩
  simp only [hdB, if_false]
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    prime_passes (C.hP p hp).1, and_true]
  exact ⟨mem_powerCandidates (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h; omega)
    hi hN hB h, hN, hB, hp5, hn79, hn157, hn313, fun e => hpX (e.symm ▸ hc.2.2.2.1), fun e => hpX (e.symm ▸ hc.2.2.2.2), C.closed13 _ hp⟩

def fastAudit : ℕ → Totals → ℕ → Bool
  | 0, r, N => tooLarge r || smallTail r (r.free.length + r.ledger) N
  | k + 1, r, N =>
    let t := r.free.length + r.ledger
    let J := nextThreshold r N
    let B := lastThreshold r t J
    tooLarge r || smallTail r t J ||
      (smallTail r t B && (possibilities r J B).all
        (fun p => smallTail r t p || fastAudit k (r.add p) (p + 1)))

theorem fast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) :
    ∀ k X N, fastAudit k (totals X) N = true → St P X [] N → downward X →
      (79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X ∧ 7 ∈ X ∧ 13 ∈ X) → False
  | 0, X, N, hg, h, _, _ => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true] at hg
    rcases hg with hu | hl
    · exact up_kill C h hu
    · exact low_kill C h hl
  | k + 1, X, N, hg, h, hw, hbase => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    have hj := jump_sound C h
    rcases hg with (hu | hl) | ⟨hcut, hall⟩
    · exact up_kill C h hu
    · exact low_kill C hj hl
    let B := cutoff X (jump X N)
    by_cases hb : ∀ p ∈ P, p < B → p ∈ X
    · exact low_kill C ⟨h.1, h.2.1, h.2.2.1, hb⟩ hcut
    push Not at hb
    obtain ⟨q, hqP, hqB, hqX⟩ := hb
    let Q := P.filter (fun p => p ∉ X)
    have hq : q ∈ Q := Finset.mem_filter.mpr ⟨hqP, hqX⟩
    have hne : Q.Nonempty := ⟨q, hq⟩
    let p := Q.min' hne
    have hpQ : p ∈ Q := Finset.min'_mem Q hne
    obtain ⟨hpP, hpX⟩ := Finset.mem_filter.mp hpQ
    have hmin : ∀ c ∈ P, c < p → c ∈ X := by
      intro c hc hcp
      by_contra hcX
      exact (not_le_of_gt hcp) (Finset.min'_le Q c (Finset.mem_filter.mpr ⟨hc, hcX⟩))
    have hpB : p < B := (Finset.min'_le Q q hq).trans_lt hqB
    have hJ : jump X N ≤ p := by by_contra! hh; exact hpX (hj.2.2.2 p hpP hh)
    have hp5 : p ≠ 5 := fun he => h5 (he ▸ hpP)
    have hpIn := least_mem_possibilities C h.1 h.2.1 hpP hpX hmin hJ hpB hp5 hbase
    have hsp : St P X [] p := ⟨h.1, h.2.1, h.2.2.1, hmin⟩
    rcases hall p hpIn with hl | ht
    · exact low_kill C hsp hl
    · rw [← totals_cons hw (C.hP p hpP).1 (C.hP p hpP).2 hp5 hpX hbase.2.2.1 hbase.2.2.2.2] at ht
      refine fast_sound C h5 k (p :: X) (p + 1) ht ?_ (down_cons C hw hpP hmin) ?_
      swap
      · exact ⟨List.mem_cons_of_mem _ hbase.1, List.mem_cons_of_mem _ hbase.2.1,
          List.mem_cons_of_mem _ hbase.2.2.1, List.mem_cons_of_mem _ hbase.2.2.2.1, List.mem_cons_of_mem _ hbase.2.2.2.2⟩
      have hin := incl hsp hpP hpX
      refine ⟨hin.1, hin.2.1, hin.2.2.1, fun x hx hxp => ?_⟩
      by_cases hxp' : x = p
      · simp [hxp']
      · exact List.mem_cons_of_mem _ (hmin x hx (by omega))

def heavyCases (k : ℕ) (r : Totals) : List ℕ → Prop
  | [] => True
  | p :: ps => fastAudit k (r.add p) (p + 1) = true ∧ heavyCases k r ps

theorem heavy_mem {k : ℕ} {r : Totals} : ∀ {ps : List ℕ}, heavyCases k r ps →
    ∀ p ∈ ps, fastAudit k (r.add p) (p + 1) = true
  | [], _, _, h => (List.not_mem_nil h).elim
  | _ :: _, hs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · exact hs.1
    · exact heavy_mem hs.2 p h

def cutAudit (k : ℕ) (r : Totals) (N : ℕ) (heavy : List ℕ) : Bool :=
  let t := r.free.length + r.ledger
  let J := nextThreshold r N
  let B := lastThreshold r t J
  tooLarge r || smallTail r t J ||
    (smallTail r t B && (possibilities r J B).all (fun p =>
      smallTail r t p || heavy.contains p || fastAudit k (r.add p) (p + 1)))

theorem combine {k N : ℕ} {r : Totals} {heavy : List ℕ}
    (h : cutAudit k r N heavy = true) (hh : heavyCases k r heavy) :
    fastAudit (k + 1) r N = true := by
  simp only [cutAudit, fastAudit, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | ⟨hc, ha⟩
  · exact Or.inl h
  · refine Or.inr ⟨hc, fun p hp => ?_⟩
    rcases ha p hp with (hl | hmem) | hn
    · exact Or.inl hl
    · exact Or.inr (heavy_mem hh p (List.contains_iff_mem.mp hmem))
    · exact Or.inr hn

end Seed13Certificate

-- uses note #204514
namespace Seed13Certificate

def cappedPositiveProducts : List Nat → Nat → List Nat
  | [], B => if B = 0 then [] else [1]
  | c :: xs, B =>
    cappedPositiveProducts xs B ++
      if c > B then []
      else (cappedPositiveProducts xs (B / c)).map (fun d => c * d)

def cappedSubProds (xs : List Nat) (B : Nat) : List Nat :=
  if xs.contains 0 then (subProds xs).filter (fun d => decide (d ≤ B))
  else cappedPositiveProducts xs B

theorem subProd_pos (xs : List Nat) (hx : 0 ∉ xs) : ∀ d ∈ subProds xs, 0 < d := by
  induction xs with
  | nil => simp [subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    intro d hd
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨k, hk, rfl⟩
    · exact ih ht d hd
    · exact Nat.mul_pos hc (ih ht k hk)

theorem cappedPositiveProducts_eq (xs : List Nat) (B : Nat) (hx : 0 ∉ xs) :
    cappedPositiveProducts xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  induction xs generalizing B with
  | nil => cases B <;> simp [cappedPositiveProducts, subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    rw [cappedPositiveProducts, subProds, List.filter_append, ih _ ht, List.filter_map]
    by_cases hB : c > B
    · simp only [hB, if_true, List.append_nil, Function.comp_def]
      have hempty : (subProds xs).filter (fun d => decide (c * d ≤ B)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have hbound := Nat.le_mul_of_pos_right c (subProd_pos xs ht d hd)
        simp [show ¬ c * d ≤ B by omega]
      rw [hempty]
      simp
    · simp only [hB, if_false, ih _ ht, Function.comp_def]
      have hfun : (fun d : Nat => decide (d ≤ B / c)) =
          (fun d : Nat => decide (c * d ≤ B)) := by
        funext d
        simp [Nat.le_div_iff_mul_le hc, Nat.mul_comm d c]
      rw [hfun]

theorem cappedSubProds_eq_filter (xs : List Nat) (B : Nat) :
    cappedSubProds xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  unfold cappedSubProds
  split
  · rfl
  · apply cappedPositiveProducts_eq
    simpa [List.contains_iff_mem] using ‹¬ xs.contains 0 = true›

theorem flatMap_filter_half (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (xs.filter (fun d => decide (d ≤ B / 2))).flatMap f =
      xs.flatMap (fun d => if 2 * d > B then [] else f d) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    by_cases hd : d ≤ B / 2
    · have hnot : ¬ 2 * d > B := by omega
      simp [hd, hnot, ih]
    · have hgt : 2 * d > B := by omega
      simp [hd, hgt, ih]

theorem cappedSubProds_flatMap (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (cappedSubProds xs (B / 2)).flatMap f =
      (subProds xs).flatMap (fun d => if 2 * d > B then [] else f d) := by
  rw [cappedSubProds_eq_filter, flatMap_filter_half]

end Seed13Certificate

namespace Seed13Certificate

def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

theorem withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

def withList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => withNat x fun y => withList xs fun ys => f (y :: ys)

theorem withList_eq {α : Type} (xs : List Nat) (f : List Nat → α) : withList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [withList, withNat_eq, ih]

def withTotals {α : Type} (r : Totals) (f : Totals → α) : α :=
  withNat r.num fun a => withNat r.den fun b => withList r.free fun xs => f ⟨a,b,xs⟩

theorem withTotals_eq {α : Type} (r : Totals) (f : Totals → α) : withTotals r f = f r := by
  simp only [withTotals, withNat_eq, withList_eq]

def valuePossibilities (r : Totals) (N B : Nat) : List Nat :=
  (cappedSubProds r.free (B / 2)).flatMap fun d =>
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 ∧ p ≠ 7 ∧ p ≠ 13 ∧ (p+1)%13 ≠ 0) &&
          !composite suggestedDivisor p

theorem valuePossibilities_eq (r : Totals) (N B : Nat) :
    valuePossibilities r N B = possibilities r N B := by
  unfold valuePossibilities possibilities
  rw [cappedSubProds_flatMap]

end Seed13Certificate

namespace Seed13Certificate
def fusedAll (r : Totals) (N B : Nat) (test : Nat → Bool) : Bool :=
  withNat r.ledger fun budget => withNat (B / 2) fun half =>
    (cappedSubProds r.free half).all fun d => withNat d fun d =>
      (List.range (budget+1)).all fun j => withNat (5^j*d) fun w =>
        withNat ((N / w).log2 + 1) fun lo => withNat ((B / w).log2 + 1) fun hi =>
          (List.range (hi-lo)).all fun a => withNat (2^(lo+a)*w-1) fun p =>
            !(decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 ∧ p ≠ 7 ∧ p ≠ 13 ∧ (p+1)%13 ≠ 0) &&
              !(withNat (suggestedDivisor p) fun v => decide (1 < v ∧ v < p ∧ p % v = 0))) || test p

theorem fusedAll_eq (r : Totals) (N B : Nat) (test : Nat → Bool) :
    fusedAll r N B test = (possibilities r N B).all test := by
  rw [← valuePossibilities_eq]
  simp only [fusedAll, valuePossibilities, powerCandidates, composite, withNat_eq, List.all_flatMap,
    List.all_filter, List.all_map, Function.comp_def]

def fusedFast : Nat → Totals → Nat → Bool
  | 0, r, N => withTotals r fun r => tooLarge r || smallTail r (r.free.length+r.ledger) N
  | k+1, r, N => withTotals r fun r =>
    withNat (r.free.length+r.ledger) fun t => withNat (nextThreshold r N) fun J =>
      tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
        smallTail r t B && fusedAll r J B (fun p => smallTail r t p || fusedFast k (r.add p) (p+1)))

theorem fusedFast_eq (k : Nat) (r : Totals) (N : Nat) : fusedFast k r N = fastAudit k r N := by
  induction k generalizing r N with
  | zero => simp only [fusedFast, withTotals_eq, fastAudit]
  | succ k ih => simp only [fusedFast, withTotals_eq, withNat_eq, fusedAll_eq, ih, fastAudit]

def fusedCut (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) : Bool :=
  withTotals r fun r => withNat (r.free.length+r.ledger) fun t => withNat (nextThreshold r N) fun J =>
    tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
      smallTail r t B && fusedAll r J B (fun p =>
        smallTail r t p || heavy.contains p || fusedFast k (r.add p) (p+1)))

theorem fusedCut_eq (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) :
    fusedCut k r N heavy = cutAudit k r N heavy := by
  simp only [fusedCut, withTotals_eq, withNat_eq, fusedAll_eq, fusedFast_eq, cutAudit]

end Seed13Certificate

namespace Seed13Certificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54)

theorem base_down : downward [79,157,313] := by
  intro x hx c hc hc2 hc5 hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · change c ∣ 2^4 * 5 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h))).elim
    · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)).elim
  · change c ∣ 2 * 79 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)
  · change c ∣ 2 * 157 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h))

theorem fixed_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha4 : padicValNat 2 n % 4 = 2)
    (h3m : 3 ∣ padicValNat 2 n)
    (verified : fastAudit 36 (totals [7,13,79,157,313]) 3 = true) :
    padicValNat 2 n < 128 := by
  by_contra! hm
  obtain ⟨hP, h5P, E⟩ := setup h hS
  rw [he] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E ha4 hm h3m
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP hK54 E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha4
  have h313 := S7 313 (by norm_num) (by decide) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by decide) (by decide) 157 h157 (by norm_num)
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 * 5 ^ 4 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 5 ^ 4) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h5m hd).mul_right _
    rw [E] at h1
    have h2 : 5 ^ 4 * 5 ∣ 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (5 ^ 4) 5]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have six : m % 12 = 6 := by omega
  have d13 : 13 ∣ 2^m+1 := by
    rw [add_comm]
    exact (show 13 ∣ 1+2^6 by decide).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul six)
  have h13 := S2 13 (by norm_num) (by decide) (by decide) d13
  have h7 := S1 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
  have closed := S4 13 (by norm_num) (by decide) (by decide) d13
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      closed13 := fun p hp hz => closed p hp (Nat.dvd_of_mod_eq_zero hz)
      hc313 := S8 313 (by norm_num) (by decide) (by decide) (by norm_num)
      led := hled
      hm := hm }
  have down : downward [7,13,79,157,313] := by
    intro x hx c hc hc2 hc5 hd
    rcases List.mem_cons.mp hx with rfl | hx
    · have hh : c ∣ 2^3 := hd
      exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hh))).elim
    rcases List.mem_cons.mp hx with rfl | hx
    · change c ∣ 2*7 at hd
      rcases hc.dvd_mul.mp hd with h | h
      · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
      · have hv := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 7)).mp h
        simp [hv]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (base_down x hx c hc hc2 hc5 hd))
  refine fast_sound C h5P 36 [7,13,79,157,313] 3 verified ?_ down (by decide)
  refine ⟨?_, by decide, by simp, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp hlt
    have := (hP p hp).1.two_le
    have := (hP p hp).2
    omega

end Seed13Certificate

namespace Seed13Certificate
theorem checkedBranch {k N : ℕ} {r : Totals} {heavy : List ℕ}
    (h : fusedCut k r N heavy = true) (hh : heavyCases k r heavy) :
    fastAudit (k+1) r N = true :=
  combine ((fusedCut_eq k r N heavy).symm.trans h) hh

set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 0 in
section
private theorem branch0 : fastAudit 33 ⟨1137980211200,624236304783,[31, 19, 3]⟩ 32 = true :=
  @checkedBranch 32 32 ⟨1137980211200,624236304783,[31, 19, 3]⟩ [] (by decide +kernel) True.intro

private theorem branch1 : fastAudit 27 ⟨752478353477276864505446400,376901997405973081589569659,[9343, 8191, 127, 31, 23]⟩ 9344 = true :=
  @checkedBranch 26 9344 ⟨752478353477276864505446400,376901997405973081589569659,[9343, 8191, 127, 31, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch2 : fastAudit 28 ⟨80530645706044184985600,40340575554529924177413,[8191, 127, 73, 31, 23]⟩ 8192 = true :=
  @checkedBranch 27 8192 ⟨80530645706044184985600,40340575554529924177413,[8191, 127, 73, 31, 23]⟩ [9343] (by decide +kernel) ⟨branch1, True.intro⟩

private theorem branch3 : fastAudit 24 ⟨464170897667805405139015754974803001344000,232457376552791324663677997076311140314639,[524287, 131071, 16381, 5119, 127, 73, 31, 23]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨464170897667805405139015754974803001344000,232457376552791324663677997076311140314639,[524287, 131071, 16381, 5119, 127, 73, 31, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch4 : fastAudit 23 ⟨943009827787362294983126977314687264931971072000,472259450955834504445053582494450347876854968337,[4194271, 253951, 16381, 5119, 127, 73, 23]⟩ 4194272 = true :=
  @checkedBranch 22 4194272 ⟨943009827787362294983126977314687264931971072000,472259450955834504445053582494450347876854968337,[4194271, 253951, 16381, 5119, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch5 : fastAudit 23 ⟨589270524640050975488842169129572107842224128000,295106717237708879619762516729708754372295414769,[2620927, 253951, 131071, 16381, 127, 73, 23]⟩ 2620928 = true :=
  @checkedBranch 22 2620928 ⟨589270524640050975488842169129572107842224128000,295106717237708879619762516729708754372295414769,[2620927, 253951, 131071, 16381, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch6 : fastAudit 23 ⟨672498223275479155851888250059574185195208704000,336787170054664911673354703537253057536221318641,[2991103, 253951, 131071, 16381, 5119, 73]⟩ 2991104 = true :=
  @checkedBranch 22 2991104 ⟨672498223275479155851888250059574185195208704000,336787170054664911673354703537253057536221318641,[2991103, 253951, 131071, 16381, 5119, 73]⟩ [] (by decide +kernel) True.intro

private theorem branch7 : fastAudit 24 ⟨224832778557843243114210756315920203776000,112596313150922890877831590399011019525647,[253951, 131071, 16381, 5119, 127, 73, 23]⟩ 253952 = true :=
  @checkedBranch 23 253952 ⟨224832778557843243114210756315920203776000,112596313150922890877831590399011019525647,[253951, 131071, 16381, 5119, 127, 73, 23]⟩ [4194271, 2620927, 2991103] (by decide +kernel) ⟨branch4, branch5, branch6, True.intro⟩

private theorem branch8 : fastAudit 22 ⟨916869352003721699298505669599788052738440077246464000,459168254413233978014688968502892671318202273897241043,[4194271, 524287, 470947, 16381, 127, 73, 31]⟩ 4194272 = true :=
  @checkedBranch 21 4194272 ⟨916869352003721699298505669599788052738440077246464000,459168254413233978014688968502892671318202273897241043,[4194271, 524287, 470947, 16381, 127, 73, 31]⟩ [] (by decide +kernel) True.intro

private theorem branch9 : fastAudit 23 ⟨218600355914857619939409191773873523876954112000,109475104115407415976385161689097502597758293133,[524287, 470947, 131071, 16381, 127, 73, 31]⟩ 524288 = true :=
  @checkedBranch 22 524288 ⟨218600355914857619939409191773873523876954112000,109475104115407415976385161689097502597758293133,[524287, 470947, 131071, 16381, 127, 73, 31]⟩ [4194271] (by decide +kernel) ⟨branch8, True.intro⟩

private theorem branch10 : fastAudit 24 ⟨416947089986529579047029861018893287424000,208807588430396740671397844480403867724659,[470947, 131071, 16381, 127, 73, 31]⟩ 470948 = true :=
  @checkedBranch 23 470948 ⟨416947089986529579047029861018893287424000,208807588430396740671397844480403867724659,[470947, 131071, 16381, 127, 73, 31]⟩ [524287] (by decide +kernel) ⟨branch9, True.intro⟩

private theorem branch11 : fastAudit 25 ⟨885335727058039484289199361753088000,443378105031769478670419058790912497,[131071, 16381, 5119, 127, 73, 31, 23]⟩ 131072 = true :=
  @checkedBranch 24 131072 ⟨885335727058039484289199361753088000,443378105031769478670419058790912497,[131071, 16381, 5119, 127, 73, 31, 23]⟩ [524287, 253951, 470947] (by decide +kernel) ⟨branch3, branch7, branch10, True.intro⟩

private theorem branch12 : fastAudit 26 ⟨6754575554336849092782587904000,3382732298004665247617085845007,[16381, 5119, 127, 73, 31, 23]⟩ 16382 = true :=
  @checkedBranch 25 16382 ⟨6754575554336849092782587904000,3382732298004665247617085845007,[16381, 5119, 127, 73, 31, 23]⟩ [131071] (by decide +kernel) ⟨branch11, True.intro⟩

private theorem branch13 : fastAudit 20 ⟨87025857882496152559710930709934374526354851495168881796841472000,43582572544995719517461681219301297229123961693217364211327500989,[2373247, 1048573, 262111, 253951, 131071, 5119, 23]⟩ 2373248 = true :=
  @checkedBranch 19 2373248 ⟨87025857882496152559710930709934374526354851495168881796841472000,43582572544995719517461681219301297229123961693217364211327500989,[2373247, 1048573, 262111, 253951, 131071, 5119, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch14 : fastAudit 21 ⟨36669517000539409517973229392770740574248814913219723264000,18364111508408403978794319014961905452371355233238413115587,[1048573, 262111, 253951, 131071, 18541, 5119, 23]⟩ 1048574 = true :=
  @checkedBranch 20 1048574 ⟨36669517000539409517973229392770740574248814913219723264000,18364111508408403978794319014961905452371355233238413115587,[1048573, 262111, 253951, 131071, 18541, 5119, 23]⟩ [2373247] (by decide +kernel) ⟨branch13, True.intro⟩

private theorem branch15 : fastAudit 22 ⟨34970843260026864597036765543271853559451993767936000,17513431595519247566735285969562353267127186407849919,[524287, 262111, 253951, 131071, 18541, 5119, 23]⟩ 524288 = true :=
  @checkedBranch 21 524288 ⟨34970843260026864597036765543271853559451993767936000,17513431595519247566735285969562353267127186407849919,[524287, 262111, 253951, 131071, 18541, 5119, 23]⟩ [1048573] (by decide +kernel) ⟨branch14, True.intro⟩

private theorem branch16 : fastAudit 23 ⟨66701590080312470621179133497756678694633472000,33404283523183385372392002795343682500476239937,[262111, 253951, 131071, 18541, 5119, 23]⟩ 262112 = true :=
  @checkedBranch 22 262112 ⟨66701590080312470621179133497756678694633472000,33404283523183385372392002795343682500476239937,[262111, 253951, 131071, 18541, 5119, 23]⟩ [524287] (by decide +kernel) ⟨branch15, True.intro⟩

private theorem branch17 : fastAudit 24 ⟨254477437432519192639707962618104774656000,127443272213617075866300928977966138393567,[253951, 131071, 18541, 8191, 5119, 23]⟩ 253952 = true :=
  @checkedBranch 23 253952 ⟨254477437432519192639707962618104774656000,127443272213617075866300928977966138393567,[253951, 131071, 18541, 8191, 5119, 23]⟩ [262111] (by decide +kernel) ⟨branch16, True.intro⟩

private theorem branch18 : fastAudit 25 ⟨1002069042309252113154091964694528000,501841978230513271718957314513296417,[131071, 18541, 8191, 5119, 31, 23]⟩ 131072 = true :=
  @checkedBranch 24 131072 ⟨1002069042309252113154091964694528000,501841978230513271718957314513296417,[131071, 18541, 8191, 5119, 31, 23]⟩ [253951] (by decide +kernel) ⟨branch17, True.intro⟩

private theorem branch19 : fastAudit 24 ⟨182905658154623169709790098131762806784000,91599578437856000687693018411603298972639,[253951, 94207, 18541, 8191, 5119]⟩ 253952 = true :=
  @checkedBranch 23 253952 ⟨182905658154623169709790098131762806784000,91599578437856000687693018411603298972639,[253951, 94207, 18541, 8191, 5119]⟩ [] (by decide +kernel) True.intro

private theorem branch20 : fastAudit 25 ⟨720237124159774956329503599624192000,360697845008903295075400445013421089,[94207, 18541, 8191, 5119, 31]⟩ 94208 = true :=
  @checkedBranch 24 94208 ⟨720237124159774956329503599624192000,360697845008903295075400445013421089,[94207, 18541, 8191, 5119, 31]⟩ [253951] (by decide +kernel) ⟨branch19, True.intro⟩

private theorem branch21 : fastAudit 26 ⟨7645180071329132943375335424000,3828779655534124800443708482527,[18541, 8191, 5119, 31, 23]⟩ 18542 = true :=
  @checkedBranch 25 18542 ⟨7645180071329132943375335424000,3828779655534124800443708482527,[18541, 8191, 5119, 31, 23]⟩ [131071, 94207] (by decide +kernel) ⟨branch18, branch20, True.intro⟩

private theorem branch22 : fastAudit 27 ⟨412316906014946227126272000,206503406263638681864177147,[8191, 5119, 127, 73, 31, 23]⟩ 8192 = true :=
  @checkedBranch 26 8192 ⟨412316906014946227126272000,206503406263638681864177147,[8191, 5119, 127, 73, 31, 23]⟩ [16381, 18541] (by decide +kernel) ⟨branch12, branch21, True.intro⟩

private theorem branch23 : fastAudit 28 ⟨50331653566277615616000,25211012851134010726917,[5119, 127, 73, 31, 23]⟩ 5120 = true :=
  @checkedBranch 27 5120 ⟨50331653566277615616000,25211012851134010726917,[5119, 127, 73, 31, 23]⟩ [8191] (by decide +kernel) ⟨branch22, True.intro⟩

private theorem branch24 : fastAudit 26 ⟨7704437741665468496455139328000,3858521955078968622941231539167,[16381, 5839, 127, 31, 23]⟩ 16382 = true :=
  @checkedBranch 25 16382 ⟨7704437741665468496455139328000,3858521955078968622941231539167,[16381, 5839, 127, 31, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch25 : fastAudit 22 ⟨829747047772813697580161313963779643599554068086784000,415537573116464710791977840500195436810071990327847613,[2096893, 524287, 131071, 11677, 127, 31, 23]⟩ 2096894 = true :=
  @checkedBranch 21 2096894 ⟨829747047772813697580161313963779643599554068086784000,415537573116464710791977840500195436810071990327847613,[2096893, 524287, 131071, 11677, 127, 31, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch26 : fastAudit 23 ⟨395702905236418101048580097021489709827751936000,198168229431098635358112140438351139905599375041,[1048447, 524287, 131071, 11677, 127, 31, 23]⟩ 1048448 = true :=
  @checkedBranch 22 1048448 ⟨395702905236418101048580097021489709827751936000,198168229431098635358112140438351139905599375041,[1048447, 524287, 131071, 11677, 127, 31, 23]⟩ [2096893] (by decide +kernel) ⟨branch25, True.intro⟩

private theorem branch27 : fastAudit 24 ⟨377417769156332122383351484309655519232000,189011203647965643812335902948218784455103,[524287, 131071, 11677, 8191, 127, 31, 23]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨377417769156332122383351484309655519232000,189011203647965643812335902948218784455103,[524287, 131071, 11677, 8191, 127, 31, 23]⟩ [1048447] (by decide +kernel) ⟨branch26, True.intro⟩

private theorem branch28 : fastAudit 25 ⟨719867265999473805205061882609664000,360510948484256988657616730813883969,[131071, 11677, 8191, 127, 31, 23]⟩ 131072 = true :=
  @checkedBranch 24 131072 ⟨719867265999473805205061882609664000,360510948484256988657616730813883969,[131071, 11677, 8191, 127, 31, 23]⟩ [524287] (by decide +kernel) ⟨branch27, True.intro⟩

private theorem branch29 : fastAudit 26 ⟨5492151382442274514809126912000,2750501243480685953854145698239,[11677, 8191, 127, 31, 23]⟩ 11678 = true :=
  @checkedBranch 25 11678 ⟨5492151382442274514809126912000,2750501243480685953854145698239,[11677, 8191, 127, 31, 23]⟩ [131071] (by decide +kernel) ⟨branch28, True.intro⟩

private theorem branch30 : fastAudit 27 ⟨470298970923298040315904000,235548620662900227271914507,[8191, 5839, 127, 31, 23]⟩ 8192 = true :=
  @checkedBranch 26 8192 ⟨470298970923298040315904000,235548620662900227271914507,[8191, 5839, 127, 31, 23]⟩ [16381, 11677] (by decide +kernel) ⟨branch24, branch29, True.intro⟩

private theorem branch31 : fastAudit 28 ⟨57409542349035405312000,28757004109742427941877,[5839, 127, 31, 23]⟩ 5840 = true :=
  @checkedBranch 27 5840 ⟨57409542349035405312000,28757004109742427941877,[5839, 127, 31, 23]⟩ [8191] (by decide +kernel) ⟨branch30, True.intro⟩

private theorem branch32 : fastAudit 25 ⟨21959006573834036685553486149766348800,10997146048517813549765273498867199867,[524287, 131071, 8191, 3967, 127, 73, 23]⟩ 524288 = true :=
  @checkedBranch 24 524288 ⟨21959006573834036685553486149766348800,10997146048517813549765273498867199867,[524287, 131071, 8191, 3967, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch33 : fastAudit 24 ⟨5755719131080787023723795361687557216665600,2882472947923052627342525602061580624339237,[524287, 262111, 131071, 3967, 127, 73, 23]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨5755719131080787023723795361687557216665600,2882472947923052627342525602061580624339237,[524287, 262111, 131071, 3967, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch34 : fastAudit 17 ⟨604448796942637865404045150357009956308494269719321399207233375283515036723480895315509248000,302707957530987309016022623861404102331610860390906623943771290332962565504320185639839745237,[2147483647, 48228331, 33554167, 10485751, 524287, 3967, 127, 73]⟩ 2147483648 = true :=
  @checkedBranch 16 2147483648 ⟨604448796942637865404045150357009956308494269719321399207233375283515036723480895315509248000,302707957530987309016022623861404102331610860390906623943771290332962565504320185639839745237,[2147483647, 48228331, 33554167, 10485751, 524287, 3967, 127, 73]⟩ [] (by decide +kernel) True.intro

private theorem branch35 : fastAudit 18 ⟨281468404895923037735766335556753890732533424030673410374314233327058626675736576000,140959377247815339948906546370270964085069403273973626651682386633309047733260892971,[48228331, 33554167, 10485751, 524287, 3967, 127, 73]⟩ 48228332 = true :=
  @checkedBranch 17 48228332 ⟨281468404895923037735766335556753890732533424030673410374314233327058626675736576000,140959377247815339948906546370270964085069403273973626651682386633309047733260892971,[48228331, 33554167, 10485751, 524287, 3967, 127, 73]⟩ [2147483647] (by decide +kernel) ⟨branch34, True.intro⟩

private theorem branch36 : fastAudit 19 ⟨5836162961139171011258824699903656023860278311733306687328813970324717568000,2922750473115383983511818942485713720532220019680416198762556942584412629441,[33554167, 10485751, 524287, 524221, 3967, 127, 73, 23]⟩ 33554168 = true :=
  @checkedBranch 18 33554168 ⟨5836162961139171011258824699903656023860278311733306687328813970324717568000,2922750473115383983511818942485713720532220019680416198762556942584412629441,[33554167, 10485751, 524287, 524221, 3967, 127, 73, 23]⟩ [48228331] (by decide +kernel) ⟨branch35, True.intro⟩

private theorem branch37 : fastAudit 20 ⟨173932578544017870187060656664282542301757513753084465909833138176000,87105439783839187052738306466845495539562046635829648185352267650823,[10485751, 4194271, 524287, 524221, 3967, 127, 73, 23]⟩ 10485752 = true :=
  @checkedBranch 19 10485752 ⟨173932578544017870187060656664282542301757513753084465909833138176000,87105439783839187052738306466845495539562046635829648185352267650823,[10485751, 4194271, 524287, 524221, 3967, 127, 73, 23]⟩ [33554167] (by decide +kernel) ⟨branch36, True.intro⟩

private theorem branch38 : fastAudit 21 ⟨16587515949644610151666819572338020420639121901136367321088000,8307029204092218769331667943177889265114348665711177786441073,[4194271, 1310719, 524287, 524221, 3967, 127, 73, 23]⟩ 4194272 = true :=
  @checkedBranch 20 4194272 ⟨16587515949644610151666819572338020420639121901136367321088000,8307029204092218769331667943177889265114348665711177786441073,[4194271, 1310719, 524287, 524221, 3967, 127, 73, 23]⟩ [10485751] (by decide +kernel) ⟨branch37, True.intro⟩

private theorem branch39 : fastAudit 22 ⟨3954802156284716430328509827769400844923534263189504000,1980565682115490098119951701541910206830781479239462063,[1310719, 524287, 524221, 131071, 3967, 127, 73, 23]⟩ 1310720 = true :=
  @checkedBranch 21 1310720 ⟨3954802156284716430328509827769400844923534263189504000,1980565682115490098119951701541910206830781479239462063,[1310719, 524287, 524221, 131071, 3967, 127, 73, 23]⟩ [4194271] (by decide +kernel) ⟨branch38, True.intro⟩

private theorem branch40 : fastAudit 22 ⟨3163835690478584477398137561144616486789588940803276800,1584449221376119365520704373356078161152140945565419021,[1048573, 524221, 131071, 3967, 127, 73, 23]⟩ 1048574 = true :=
  @checkedBranch 21 1048574 ⟨3163835690478584477398137561144616486789588940803276800,1584449221376119365520704373356078161152140945565419021,[1048573, 524221, 131071, 3967, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch41 : fastAudit 22 ⟨6128398497649011749653593158891098887426429852372172800,3069103979298246446997204023789140499851318821828102831,[2031103, 524287, 524221, 131071, 127, 73, 23]⟩ 2031104 = true :=
  @checkedBranch 21 2031104 ⟨6128398497649011749653593158891098887426429852372172800,3069103979298246446997204023789140499851318821828102831,[2031103, 524287, 524221, 131071, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch42 : fastAudit 23 ⟨3017274594333432335150535452094574619234874163200,1511052851233170571358126113638323856471739159377,[524287, 524221, 131071, 3967, 127, 73, 23]⟩ 524288 = true :=
  @checkedBranch 22 524288 ⟨3017274594333432335150535452094574619234874163200,1511052851233170571358126113638323856471739159377,[524287, 524221, 131071, 3967, 127, 73, 23]⟩ [1310719, 1048573, 2031103] (by decide +kernel) ⟨branch39, branch40, branch41, True.intro⟩

private theorem branch43 : fastAudit 24 ⟨5754994572321762724209853080929898489446400,2882110087095752081127562029267030951505071,[524221, 131071, 3967, 127, 73, 23]⟩ 524222 = true :=
  @checkedBranch 23 524222 ⟨5754994572321762724209853080929898489446400,2882110087095752081127562029267030951505071,[524221, 131071, 3967, 127, 73, 23]⟩ [524287] (by decide +kernel) ⟨branch42, True.intro⟩

private theorem branch44 : fastAudit 23 ⟨2473946219797668201685056617541992593096074854400,1238953169895130249442246381854914768695363865051,[524287, 429823, 262111, 131071, 3967, 127]⟩ 524288 = true :=
  @checkedBranch 22 524288 ⟨2473946219797668201685056617541992593096074854400,1238953169895130249442246381854914768695363865051,[524287, 429823, 262111, 131071, 3967, 127]⟩ [] (by decide +kernel) True.intro

private theorem branch45 : fastAudit 24 ⟨4718677939982735064859498248180375276748800,2363120142012161753852844685935212524238373,[429823, 262111, 131071, 3967, 127]⟩ 429824 = true :=
  @checkedBranch 23 429824 ⟨4718677939982735064859498248180375276748800,2363120142012161753852844685935212524238373,[429823, 262111, 131071, 3967, 127]⟩ [524287] (by decide +kernel) ⟨branch44, True.intro⟩

private theorem branch46 : fastAudit 25 ⟨10978163015519689605186072085738291200,5497891322735548711569284765904133851,[262111, 131071, 3967, 127, 73, 23]⟩ 262112 = true :=
  @checkedBranch 24 262112 ⟨10978163015519689605186072085738291200,5497891322735548711569284765904133851,[262111, 131071, 3967, 127, 73, 23]⟩ [524287, 524221, 429823] (by decide +kernel) ⟨branch33, branch43, branch45, True.intro⟩

private theorem branch47 : fastAudit 24 ⟨3597324456925491889827372101054723260416000,1801541468522139697908997339310925815012073,[524287, 163819, 131071, 3967, 127, 73, 23]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨3597324456925491889827372101054723260416000,1801541468522139697908997339310925815012073,[524287, 163819, 131071, 3967, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch48 : fastAudit 25 ⟨6861351884699806003241295053586432000,3436174210922909967077187378880128279,[163819, 131071, 3967, 127, 73, 23]⟩ 163820 = true :=
  @checkedBranch 24 163820 ⟨6861351884699806003241295053586432000,3436174210922909967077187378880128279,[163819, 131071, 3967, 127, 73, 23]⟩ [524287] (by decide +kernel) ⟨branch47, True.intro⟩

private theorem branch49 : fastAudit 24 ⟨3282959318814483820636988393334668210995200,1644106325691558679130557683901142981716101,[524287, 149503, 131071, 8191, 3967, 127, 23]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨3282959318814483820636988393334668210995200,1644106325691558679130557683901142981716101,[524287, 149503, 131071, 8191, 3967, 127, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch50 : fastAudit 24 ⟨6565117133889022698934954084424869950259200,3287814393361532180768159065574964963371781,[1048447, 149503, 131071, 3967, 127, 23]⟩ 1048448 = true :=
  @checkedBranch 23 1048448 ⟨6565117133889022698934954084424869950259200,3287814393361532180768159065574964963371781,[1048447, 149503, 131071, 3967, 127, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch51 : fastAudit 25 ⟨6261747968319862023614861284894310400,3135889933741555062648049034023622523,[149503, 131071, 8191, 3967, 127, 23]⟩ 149504 = true :=
  @checkedBranch 24 149504 ⟨6261747968319862023614861284894310400,3135889933741555062648049034023622523,[149503, 131071, 8191, 3967, 127, 23]⟩ [524287, 1048447] (by decide +kernel) ⟨branch49, branch50, True.intro⟩

private theorem branch52 : fastAudit 24 ⟨5171785228269392320181557057992970469376000,2590036840200866929427167449179704045475973,[524287, 235519, 131071, 8191, 3967, 127, 73]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨5171785228269392320181557057992970469376000,2590036840200866929427167449179704045475973,[524287, 235519, 131071, 8191, 3967, 127, 73]⟩ [] (by decide +kernel) True.intro

private theorem branch53 : fastAudit 25 ⟨9864397484339508667338480106340352000,4940112648608237338379871042348377979,[235519, 131071, 8191, 3967, 127, 73]⟩ 235520 = true :=
  @checkedBranch 24 235520 ⟨9864397484339508667338480106340352000,4940112648608237338379871042348377979,[235519, 131071, 8191, 3967, 127, 73]⟩ [524287] (by decide +kernel) ⟨branch52, True.intro⟩

private theorem branch54 : fastAudit 24 ⟨9438508041591640984331341630837171106611200,4726826306012072173400759151103596448433541,[524287, 429823, 131071, 8191, 3967, 127]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨9438508041591640984331341630837171106611200,4726826306012072173400759151103596448433541,[524287, 429823, 131071, 8191, 3967, 127]⟩ [] (by decide +kernel) True.intro

private theorem branch55 : fastAudit 25 ⟨18002525408919603317892726194071142400,9015722888441010693381218971867691643,[429823, 131071, 8191, 3967, 127]⟩ 429824 = true :=
  @checkedBranch 24 429824 ⟨18002525408919603317892726194071142400,9015722888441010693381218971867691643,[429823, 131071, 8191, 3967, 127]⟩ [524287] (by decide +kernel) ⟨branch54, True.intro⟩

private theorem branch56 : fastAudit 26 ⟨41883481166523049708468410777600,20975431487940409641599493214341,[131071, 8191, 3967, 127, 73, 23]⟩ 131072 = true :=
  @checkedBranch 25 131072 ⟨41883481166523049708468410777600,20975431487940409641599493214341,[131071, 8191, 3967, 127, 73, 23]⟩ [524287, 262111, 163819, 149503, 235519, 429823] (by decide +kernel) ⟨branch32, branch46, branch48, branch51, branch53, branch55, True.intro⟩

private theorem branch57 : fastAudit 23 ⟨15088243580384762931535387493965421552269787136000,7556195297324054233423077279445337142900920141553,[1048573, 1048447, 81919, 3967, 127, 73, 23]⟩ 1048574 = true :=
  @checkedBranch 22 1048574 ⟨15088243580384762931535387493965421552269787136000,7556195297324054233423077279445337142900920141553,[1048573, 1048447, 81919, 3967, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch58 : fastAudit 24 ⟨14389297827701967559309488404218893041664000,7206170001825389585105736347822552309568261,[1048447, 524287, 81919, 3967, 127, 73, 23]⟩ 1048448 = true :=
  @checkedBranch 23 1048448 ⟨14389297827701967559309488404218893041664000,7206170001825389585105736347822552309568261,[1048447, 524287, 81919, 3967, 127, 73, 23]⟩ [1048573] (by decide +kernel) ⟨branch57, True.intro⟩

private theorem branch59 : fastAudit 25 ⟨13724379108646272928470928843603968000,6873184816996366611860910802188906363,[524287, 81919, 8191, 3967, 127, 73, 23]⟩ 524288 = true :=
  @checkedBranch 24 524288 ⟨13724379108646272928470928843603968000,6873184816996366611860910802188906363,[524287, 81919, 8191, 3967, 127, 73, 23]⟩ [1048447] (by decide +kernel) ⟨branch58, True.intro⟩

private theorem branch60 : fastAudit 26 ⟨26177175729076906067792756736000,13109584668314046718421228834949,[81919, 8191, 3967, 127, 73, 23]⟩ 81920 = true :=
  @checkedBranch 25 81920 ⟨26177175729076906067792756736000,13109584668314046718421228834949,[81919, 8191, 3967, 127, 73, 23]⟩ [524287] (by decide +kernel) ⟨branch59, True.intro⟩

private theorem branch61 : fastAudit 25 ⟨5316856633203102022191813937751654400,2662684199373619421133564467108089563,[131071, 126943, 8191, 127, 73, 23]⟩ 131072 = true :=
  @checkedBranch 24 131072 ⟨5316856633203102022191813937751654400,2662684199373619421133564467108089563,[131071, 126943, 8191, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch62 : fastAudit 25 ⟨10632415205704738443303991202178662400,5324738639226211443360771765212506683,[262111, 126943, 127, 73, 23]⟩ 262112 = true :=
  @checkedBranch 24 262112 ⟨10632415205704738443303991202178662400,5324738639226211443360771765212506683,[262111, 126943, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch63 : fastAudit 26 ⟨40564396920800033738646041395200,20314823258948351817973193666853,[126943, 8191, 127, 73, 23]⟩ 126944 = true :=
  @checkedBranch 25 126944 ⟨40564396920800033738646041395200,20314823258948351817973193666853,[126943, 8191, 127, 73, 23]⟩ [131071, 262111] (by decide +kernel) ⟨branch61, branch62, True.intro⟩

private theorem branch64 : fastAudit 24 ⟨6564290684054510607301863670435665464524800,3287409910285846780636555043156067538531503,[524221, 149503, 3967, 127, 23]⟩ 524222 = true :=
  @checkedBranch 23 524222 ⟨6564290684054510607301863670435665464524800,3287409910285846780636555043156067538531503,[524221, 149503, 3967, 127, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch65 : fastAudit 25 ⟨12521967189577145955915363472795238400,6271038188637705816128226536434190043,[262111, 149503, 3967, 127, 23]⟩ 262112 = true :=
  @checkedBranch 24 262112 ⟨12521967189577145955915363472795238400,6271038188637705816128226536434190043,[262111, 149503, 3967, 127, 23]⟩ [524221] (by decide +kernel) ⟨branch64, True.intro⟩

private theorem branch66 : fastAudit 26 ⟨47773345705565353573721781043200,23925124045300295737791342356613,[149503, 8191, 3967, 127, 23]⟩ 149504 = true :=
  @checkedBranch 25 149504 ⟨47773345705565353573721781043200,23925124045300295737791342356613,[149503, 8191, 3967, 127, 23]⟩ [262111] (by decide +kernel) ⟨branch65, True.intro⟩

private theorem branch67 : fastAudit 26 ⟨23700058221120312124463539814400,11869023866195240456611375614957,[74167, 8191, 3967, 23]⟩ 74168 = true :=
  @checkedBranch 25 74168 ⟨23700058221120312124463539814400,11869023866195240456611375614957,[74167, 8191, 3967, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch68 : fastAudit 24 ⟨4136923125464315673301477916212931749478400,2071771246156564143586737793969797482869029,[524287, 262111, 94207, 3967, 127, 73]⟩ 524288 = true :=
  @checkedBranch 23 524288 ⟨4136923125464315673301477916212931749478400,2071771246156564143586737793969797482869029,[524287, 262111, 94207, 3967, 127, 73]⟩ [] (by decide +kernel) True.intro

private theorem branch69 : fastAudit 25 ⟨7890554667404776903727489311624396800,3951597590931234502451401224844021467,[262111, 94207, 3967, 127, 73]⟩ 262112 = true :=
  @checkedBranch 24 262112 ⟨7890554667404776903727489311624396800,3951597590931234502451401224844021467,[262111, 94207, 3967, 127, 73]⟩ [524287] (by decide +kernel) ⟨branch68, True.intro⟩

private theorem branch70 : fastAudit 26 ⟨30103752088438441977961670246400,15076046373220637449215794929797,[94207, 8191, 3967, 127, 73]⟩ 94208 = true :=
  @checkedBranch 25 94208 ⟨30103752088438441977961670246400,15076046373220637449215794929797,[94207, 8191, 3967, 127, 73]⟩ [262111] (by decide +kernel) ⟨branch69, True.intro⟩

private theorem branch71 : fastAudit 27 ⟨319545602161583326022860800,160031063224820209211797371,[8191, 3967, 127, 73, 23]⟩ 8192 = true :=
  @checkedBranch 26 8192 ⟨319545602161583326022860800,160031063224820209211797371,[8191, 3967, 127, 73, 23]⟩ [131071, 81919, 126943, 149503, 74167, 94207] (by decide +kernel) ⟨branch56, branch60, branch63, branch66, branch67, branch70, True.intro⟩

private theorem branch72 : fastAudit 24 ⟨21595455319654506671128401903710143669862400,10815024742894300494608817625981581516557583,[1015423, 524287, 131071, 127, 73, 23]⟩ 1015424 = true :=
  @checkedBranch 23 1015424 ⟨21595455319654506671128401903710143669862400,10815024742894300494608817625981581516557583,[1015423, 524287, 131071, 127, 73, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch73 : fastAudit 25 ⟨21267426532812408088767255751006617600,10650758100707094968903420176597911921,[524287, 131071, 7933, 127, 73, 23]⟩ 524288 = true :=
  @checkedBranch 24 524288 ⟨21267426532812408088767255751006617600,10650758100707094968903420176597911921,[524287, 131071, 7933, 127, 73, 23]⟩ [1015423] (by decide +kernel) ⟨branch72, True.intro⟩

private theorem branch74 : fastAudit 26 ⟨40564396920800033738646041395200,20314747649106491232671075530383,[131071, 7933, 127, 73, 23]⟩ 131072 = true :=
  @checkedBranch 25 131072 ⟨40564396920800033738646041395200,20314747649106491232671075530383,[131071, 7933, 127, 73, 23]⟩ [524287] (by decide +kernel) ⟨branch73, True.intro⟩

private theorem branch75 : fastAudit 27 ⟨309481788031006116780441600,154990407100781189070588273,[7933, 127, 73, 23]⟩ 7934 = true :=
  @checkedBranch 26 7934 ⟨309481788031006116780441600,154990407100781189070588273,[7933, 127, 73, 23]⟩ [131071] (by decide +kernel) ⟨branch74, True.intro⟩

private theorem branch76 : fastAudit 22 ⟨170699530429664319729224748936310801935238101467136000,85486351470595520443870378577641311256285168083099597,[655351, 524287, 131071, 126943, 9343, 127, 23]⟩ 655352 = true :=
  @checkedBranch 21 655352 ⟨170699530429664319729224748936310801935238101467136000,85486351470595520443870378577641311256285168083099597,[655351, 524287, 131071, 126943, 9343, 127, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch77 : fastAudit 23 ⟨260469992354741146329338659127172575860359168000,130443611851657387329645302406864888061947213147,[524287, 131071, 126943, 81919, 9343, 127, 23]⟩ 524288 = true :=
  @checkedBranch 22 524288 ⟨260469992354741146329338659127172575860359168000,130443611851657387329645302406864888061947213147,[524287, 131071, 126943, 81919, 9343, 127, 23]⟩ [655351] (by decide +kernel) ⟨branch76, True.intro⟩

private theorem branch78 : fastAudit 24 ⟨496807083806497852953603094343514587136000,248801919276383712221827553242527257135781,[131071, 126943, 81919, 9343, 127, 23]⟩ 131072 = true :=
  @checkedBranch 23 131072 ⟨496807083806497852953603094343514587136000,248801919276383712221827553242527257135781,[131071, 126943, 81919, 9343, 127, 23]⟩ [524287] (by decide +kernel) ⟨branch77, True.intro⟩

private theorem branch79 : fastAudit 25 ⟨3790337248279555152539086107967488000,1898222484579988801655801460601714011,[126943, 81919, 9343, 127, 23]⟩ 126944 = true :=
  @checkedBranch 24 126944 ⟨3790337248279555152539086107967488000,1898222484579988801655801460601714011,[126943, 81919, 9343, 127, 23]⟩ [131071] (by decide +kernel) ⟨branch78, True.intro⟩

private theorem branch80 : fastAudit 26 ⟨29858341065978345983576113152000,14953345080705425282652855695877,[81919, 9343, 3967, 127, 23]⟩ 81920 = true :=
  @checkedBranch 25 81920 ⟨29858341065978345983576113152000,14953345080705425282652855695877,[81919, 9343, 3967, 127, 23]⟩ [126943] (by decide +kernel) ⟨branch79, True.intro⟩

private theorem branch81 : fastAudit 27 ⟨364481702465555981244825600,182538178941459554958591483,[9343, 3967, 127, 23]⟩ 9344 = true :=
  @checkedBranch 26 9344 ⟨364481702465555981244825600,182538178941459554958591483,[9343, 3967, 127, 23]⟩ [81919] (by decide +kernel) ⟨branch80, True.intro⟩

private theorem branch82 : fastAudit 28 ⟨39007031513865152102400,19537426837360543182981,[3967, 127, 73, 23]⟩ 3968 = true :=
  @checkedBranch 27 3968 ⟨39007031513865152102400,19537426837360543182981,[3967, 127, 73, 23]⟩ [8191, 7933, 9343] (by decide +kernel) ⟨branch71, branch75, branch81, True.intro⟩

private theorem branch83 : fastAudit 25 ⟨485377192368543992309013295398912000,243082297593860782539304188639224133,[81919, 9343, 8191, 7873, 23]⟩ 81920 = true :=
  @checkedBranch 24 81920 ⟨485377192368543992309013295398912000,243082297593860782539304188639224133,[81919, 9343, 8191, 7873, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch84 : fastAudit 24 ⟨48913595334624599698545429435848117452800,24496195894507936544934584420061826676451,[131071, 62983, 9343, 8191, 23]⟩ 131072 = true :=
  @checkedBranch 23 131072 ⟨48913595334624599698545429435848117452800,24496195894507936544934584420061826676451,[131071, 62983, 9343, 8191, 23]⟩ [] (by decide +kernel) True.intro

private theorem branch85 : fastAudit 25 ⟨373181116749760434711802897917542400,186892568871130429652131931701610781,[62983, 9343, 8191, 23]⟩ 62984 = true :=
  @checkedBranch 24 62984 ⟨373181116749760434711802897917542400,186892568871130429652131931701610781,[62983, 9343, 8191, 23]⟩ [131071] (by decide +kernel) ⟨branch84, True.intro⟩

private theorem branch86 : fastAudit 26 ⟨5925014555280078031115884953600,2967349425577226071354681925307,[9343, 8191, 7873, 23]⟩ 9344 = true :=
  @checkedBranch 25 9344 ⟨5925014555280078031115884953600,2967349425577226071354681925307,[9343, 8191, 7873, 23]⟩ [81919, 62983] (by decide +kernel) ⟨branch83, branch85, True.intro⟩

private theorem branch87 : fastAudit 27 ⟨634098304289391912576614400,317601351340814093048772549,[8191, 7873, 73, 23]⟩ 8192 = true :=
  @checkedBranch 26 8192 ⟨634098304289391912576614400,317601351340814093048772549,[8191, 7873, 73, 23]⟩ [9343] (by decide +kernel) ⟨branch86, True.intro⟩

private theorem branch88 : fastAudit 28 ⟨77404578160326161203200,38774429415311206574139,[7873, 73, 23]⟩ 7874 = true :=
  @checkedBranch 27 7874 ⟨77404578160326161203200,38774429415311206574139,[7873, 73, 23]⟩ [8191] (by decide +kernel) ⟨branch87, True.intro⟩

private theorem branch89 : fastAudit 29 ⟨9830401087163596800,4924987859178357243,[127, 73, 31, 23]⟩ 128 = true :=
  @checkedBranch 28 128 ⟨9830401087163596800,4924987859178357243,[127, 73, 31, 23]⟩ [8191, 5119, 5839, 3967, 7873] (by decide +kernel) ⟨branch2, branch23, branch31, branch82, branch88, True.intro⟩

private theorem branch90 : fastAudit 30 ⟨76800008493465600,38779431962034309,[73, 31, 23]⟩ 74 = true :=
  @checkedBranch 29 74 ⟨76800008493465600,38779431962034309,[73, 31, 23]⟩ [127] (by decide +kernel) ⟨branch89, True.intro⟩

private theorem branch91 : fastAudit 24 ⟨2384110022886647617143884828639232000,1193967342862488721872223049716042407,[8191, 5113, 733, 61, 37]⟩ 8192 = true :=
  @checkedBranch 23 8192 ⟨2384110022886647617143884828639232000,1193967342862488721872223049716042407,[8191, 5113, 733, 61, 37]⟩ [] (by decide +kernel) True.intro

private theorem branch92 : fastAudit 25 ⟨291029055528155226702134378496000,145765760329933917943135520658777,[5113, 733, 61, 37]⟩ 5114 = true :=
  @checkedBranch 24 5114 ⟨291029055528155226702134378496000,145765760329933917943135520658777,[5113, 733, 61, 37]⟩ [8191] (by decide +kernel) ⟨branch91, True.intro⟩

private theorem branch93 : fastAudit 26 ⟨56908301824042867951140864000,28508852010548389975187858529,[2557, 733, 61, 37]⟩ 2558 = true :=
  @checkedBranch 25 2558 ⟨56908301824042867951140864000,28508852010548389975187858529,[2557, 733, 61, 37]⟩ [5113] (by decide +kernel) ⟨branch92, True.intro⟩

private theorem branch94 : fastAudit 20 ⟨199796670922189745489459520281099220031452018728471887872000,100058352974020716644334757287526964105529470974484331678243,[1048447, 524287, 499423, 131071, 1279, 733, 37]⟩ 1048448 = true :=
  @checkedBranch 19 1048448 ⟨199796670922189745489459520281099220031452018728471887872000,100058352974020716644334757287526964105529470974484331678243,[1048447, 524287, 499423, 131071, 1279, 733, 37]⟩ [] (by decide +kernel) True.intro

private theorem branch95 : fastAudit 19 ⟨173397936386582658797428212785398142287136326397916354271248384000,86837742853916333374835450141883313865229967504096691417928430653,[1048447, 867871, 524287, 499423, 131071, 1279]⟩ 1048448 = true :=
  @checkedBranch 18 1048448 ⟨173397936386582658797428212785398142287136326397916354271248384000,86837742853916333374835450141883313865229967504096691417928430653,[1048447, 867871, 524287, 499423, 131071, 1279]⟩ [] (by decide +kernel) True.intro

private theorem branch96 : fastAudit 20 ⟨165385347090730926853242328456345133270449584908280004608000,82825114530268419266625256347610622058368203165345211935299,[867871, 524287, 499423, 131071, 8191, 1279]⟩ 867872 = true :=
  @checkedBranch 19 867872 ⟨165385347090730926853242328456345133270449584908280004608000,82825114530268419266625256347610622058368203165345211935299,[867871, 524287, 499423, 131071, 8191, 1279]⟩ [1048447] (by decide +kernel) ⟨branch95, True.intro⟩

private theorem branch97 : fastAudit 21 ⟨190564215795337246567745391551225449456198131646464000,95434822145535937099667181352540437528582246860818269,[524287, 499423, 131071, 8191, 1279, 733, 37]⟩ 524288 = true :=
  @checkedBranch 20 524288 ⟨190564215795337246567745391551225449456198131646464000,95434822145535937099667181352540437528582246860818269,[524287, 499423, 131071, 8191, 1279, 733, 37]⟩ [1048447, 867871] (by decide +kernel) ⟨branch94, branch96, True.intro⟩

private theorem branch98 : fastAudit 22 ⟨363472396460222714553347380735827349579235328000,182027824732514704922432143754356750269570381987,[499423, 131071, 8191, 1279, 733, 37]⟩ 499424 = true :=
  @checkedBranch 21 499424 ⟨363472396460222714553347380735827349579235328000,182027824732514704922432143754356750269570381987,[499423, 131071, 8191, 1279, 733, 37]⟩ [524287] (by decide +kernel) ⟨branch97, True.intro⟩

private theorem branch99 : fastAudit 22 ⟨190760709899768325424903466111819172192190464000,95533235690915640292745051052110539902862628259,[262111, 131071, 15607, 1279, 733, 37]⟩ 262112 = true :=
  @checkedBranch 21 262112 ⟨190760709899768325424903466111819172192190464000,95533235690915640292745051052110539902862628259,[262111, 131071, 15607, 1279, 733, 37]⟩ [] (by decide +kernel) True.intro

private theorem branch100 : fastAudit 23 ⟨727783199165884528083046430960120758272000,364476255063372541758053080763915058516669,[131071, 15607, 8191, 1279, 733, 37]⟩ 131072 = true :=
  @checkedBranch 22 131072 ⟨727783199165884528083046430960120758272000,364476255063372541758053080763915058516669,[131071, 15607, 8191, 1279, 733, 37]⟩ [499423, 262111] (by decide +kernel) ⟨branch98, branch99, True.intro⟩

private theorem branch101 : fastAudit 24 ⟨5552545159651828980125781486206976000,2780754362623101538540585490031471939,[15607, 8191, 1279, 733, 37]⟩ 15608 = true :=
  @checkedBranch 23 15608 ⟨5552545159651828980125781486206976000,2780754362623101538540585490031471939,[15607, 8191, 1279, 733, 37]⟩ [131071] (by decide +kernel) ⟨branch100, True.intro⟩

private theorem branch102 : fastAudit 25 ⟨355749946159138197086480105472000,178173535120337126836713365158677,[8191, 1951, 1279, 733, 37]⟩ 8192 = true :=
  @checkedBranch 24 8192 ⟨355749946159138197086480105472000,178173535120337126836713365158677,[8191, 1951, 1279, 733, 37]⟩ [15607] (by decide +kernel) ⟨branch101, True.intro⟩

private theorem branch103 : fastAudit 26 ⟨43426507099504174449033216000,21752354428071923676805440747,[1951, 1279, 733, 37]⟩ 1952 = true :=
  @checkedBranch 25 1952 ⟨43426507099504174449033216000,21752354428071923676805440747,[1951, 1279, 733, 37]⟩ [8191] (by decide +kernel) ⟨branch102, True.intro⟩

private theorem branch104 : fastAudit 27 ⟨22247186014090253303808000,11149335944680637456076597,[1279, 733, 61, 37]⟩ 1280 = true :=
  @checkedBranch 26 1280 ⟨22247186014090253303808000,11149335944680637456076597,[1279, 733, 61, 37]⟩ [2557, 1951] (by decide +kernel) ⟨branch93, branch103, True.intro⟩

private theorem branch105 : fastAudit 28 ⟨17380614073508010393600,8717229041970787690443,[733, 61, 37]⟩ 734 = true :=
  @checkedBranch 27 734 ⟨17380614073508010393600,8717229041970787690443,[733, 61, 37]⟩ [1279] (by decide +kernel) ⟨branch104, True.intro⟩

private theorem branch106 : fastAudit 29 ⟨23679310726850150400,11892536210055644871,[367, 61, 37]⟩ 368 = true :=
  @checkedBranch 28 368 ⟨23679310726850150400,11892536210055644871,[367, 61, 37]⟩ [733] (by decide +kernel) ⟨branch105, True.intro⟩

private theorem branch107 : fastAudit 30 ⟨64345953062092800,32404730817590313,[61, 37, 23]⟩ 62 = true :=
  @checkedBranch 29 62 ⟨64345953062092800,32404730817590313,[61, 37, 23]⟩ [367] (by decide +kernel) ⟨branch106, True.intro⟩

private theorem branch108 : fastAudit 31 ⟨1037837952614400,531225095370333,[37, 31, 23]⟩ 38 = true :=
  @checkedBranch 30 38 ⟨1037837952614400,531225095370333,[37, 31, 23]⟩ [73, 61] (by decide +kernel) ⟨branch90, branch107, True.intro⟩

private theorem branch109 : fastAudit 32 ⟨27311525068800,14357435010009,[31, 23, 19]⟩ 32 = true :=
  @checkedBranch 31 32 ⟨27311525068800,14357435010009,[31, 23, 19]⟩ [37] (by decide +kernel) ⟨branch108, True.intro⟩

private theorem branch110 : fastAudit 33 ⟨853485158400,463143064839,[23, 19]⟩ 24 = true :=
  @checkedBranch 32 24 ⟨853485158400,463143064839,[23, 19]⟩ [31] (by decide +kernel) ⟨branch109, True.intro⟩

private theorem branch111 : fastAudit 34 ⟨35561881600,20136654993,[19, 3]⟩ 20 = true :=
  @checkedBranch 33 20 ⟨35561881600,20136654993,[19, 3]⟩ [31, 23] (by decide +kernel) ⟨branch0, branch110, True.intro⟩

private theorem branch112 : fastAudit 24 ⟨505328196780383169933488508408692736000,253070083445408109370231847013272096733,[131071, 12703, 8191, 1951, 127, 43]⟩ 131072 = true :=
  @checkedBranch 23 131072 ⟨505328196780383169933488508408692736000,253070083445408109370231847013272096733,[131071, 12703, 8191, 1951, 127, 43]⟩ [] (by decide +kernel) True.intro

private theorem branch113 : fastAudit 25 ⟨3855348181002679213970096652288000,1930786241391368871605708715225123,[12703, 8191, 1951, 127, 43]⟩ 12704 = true :=
  @checkedBranch 24 12704 ⟨3855348181002679213970096652288000,1930786241391368871605708715225123,[12703, 8191, 1951, 127, 43]⟩ [131071] (by decide +kernel) ⟨branch112, True.intro⟩

private theorem branch114 : fastAudit 26 ⟨303475140192276386490089472000,151994508493377066173794278141,[8191, 1951, 397, 127, 43]⟩ 8192 = true :=
  @checkedBranch 25 8192 ⟨303475140192276386490089472000,151994508493377066173794278141,[8191, 1951, 397, 127, 43]⟩ [12703] (by decide +kernel) ⟨branch113, True.intro⟩

private theorem branch115 : fastAudit 27 ⟨37045305199252488585216000,18556282321252236134024451,[1951, 397, 127, 43]⟩ 1952 = true :=
  @checkedBranch 26 1952 ⟨37045305199252488585216000,18556282321252236134024451,[1951, 397, 127, 43]⟩ [8191] (by decide +kernel) ⟨branch114, True.intro⟩

private theorem branch116 : fastAudit 28 ⟨18978127663551479808000,9511164695670033897501,[397, 127, 61, 43]⟩ 398 = true :=
  @checkedBranch 27 398 ⟨18978127663551479808000,9511164695670033897501,[397, 127, 61, 43]⟩ [1951] (by decide +kernel) ⟨branch115, True.intro⟩

private theorem branch117 : fastAudit 29 ⟨47683737848119296000,23957593691864065233,[199, 127, 61, 43]⟩ 200 = true :=
  @checkedBranch 28 200 ⟨47683737848119296000,23957593691864065233,[199, 127, 61, 43]⟩ [397] (by decide +kernel) ⟨branch116, True.intro⟩

private theorem branch118 : fastAudit 30 ⟨238418689240596480,120389918049568167,[127, 61, 43]⟩ 128 = true :=
  @checkedBranch 29 128 ⟨238418689240596480,120389918049568167,[127, 61, 43]⟩ [199] (by decide +kernel) ⟨branch117, True.intro⟩

private theorem branch119 : fastAudit 31 ⟨1862646009692160,947952110626521,[61, 43]⟩ 62 = true :=
  @checkedBranch 30 62 ⟨1862646009692160,947952110626521,[61, 43]⟩ [127] (by decide +kernel) ⟨branch118, True.intro⟩

private theorem branch120 : fastAudit 32 ⟨30042677575680,15540198534861,[43, 31]⟩ 44 = true :=
  @checkedBranch 31 44 ⟨30042677575680,15540198534861,[43, 31]⟩ [61] (by decide +kernel) ⟨branch119, True.intro⟩

private theorem branch121 : fastAudit 33 ⟨682788126720,361399965927,[31, 11]⟩ 32 = true :=
  @checkedBranch 32 32 ⟨682788126720,361399965927,[31, 11]⟩ [43] (by decide +kernel) ⟨branch120, True.intro⟩

private theorem branch122 : fastAudit 23 ⟨121434482609372971857277579025088379644542976000,60814533084375394612841134859876628587088281751,[131071, 40903, 16381, 1213, 31, 11]⟩ 131072 = true :=
  @checkedBranch 22 131072 ⟨121434482609372971857277579025088379644542976000,60814533084375394612841134859876628587088281751,[131071, 40903, 16381, 1213, 31, 11]⟩ [] (by decide +kernel) True.intro

private theorem branch123 : fastAudit 24 ⟨926471577525123381479473716927248990208000,463981606033183500643476702396995739615081,[40903, 16381, 1213, 31, 11]⟩ 40904 = true :=
  @checkedBranch 23 40904 ⟨926471577525123381479473716927248990208000,463981606033183500643476702396995739615081,[40903, 16381, 1213, 31, 11]⟩ [131071] (by decide +kernel) ⟨branch122, True.intro⟩

private theorem branch124 : fastAudit 25 ⟨22649901660598557145498575125348352000,11343461507302239460271293117790766927,[16381, 5113, 1213, 31, 11]⟩ 16382 = true :=
  @checkedBranch 24 16382 ⟨22649901660598557145498575125348352000,11343461507302239460271293117790766927,[16381, 5113, 1213, 31, 11]⟩ [40903] (by decide +kernel) ⟨branch123, True.intro⟩

private theorem branch125 : fastAudit 26 ⟨1382609062422082599529884942336000,692476741792457082001788237457467,[8191, 5113, 1213, 31, 11]⟩ 8192 = true :=
  @checkedBranch 25 8192 ⟨1382609062422082599529884942336000,692476741792457082001788237457467,[8191, 5113, 1213, 31, 11]⟩ [16381] (by decide +kernel) ⟨branch124, True.intro⟩

private theorem branch126 : fastAudit 27 ⟨168775520315195629825425408000,84541172236901120986666858437,[5113, 1213, 31, 11]⟩ 5114 = true :=
  @checkedBranch 26 5114 ⟨168775520315195629825425408000,84541172236901120986666858437,[5113, 1213, 31, 11]⟩ [8191] (by decide +kernel) ⟨branch125, True.intro⟩

private theorem branch127 : fastAudit 28 ⟨33002643784746896719872000,16534553537434211028098349,[2557, 1213, 31, 11]⟩ 2558 = true :=
  @checkedBranch 27 2558 ⟨33002643784746896719872000,16534553537434211028098349,[2557, 1213, 31, 11]⟩ [5113] (by decide +kernel) ⟨branch126, True.intro⟩

private theorem branch128 : fastAudit 29 ⟨12901737210612547584000,6466387773732581551857,[1279, 1213, 31, 11]⟩ 1280 = true :=
  @checkedBranch 28 1280 ⟨12901737210612547584000,6466387773732581551857,[1279, 1213, 31, 11]⟩ [2557] (by decide +kernel) ⟨branch127, True.intro⟩

private theorem branch129 : fastAudit 30 ⟨10079482195791052800,5055815303934778383,[1213, 31, 11]⟩ 1214 = true :=
  @checkedBranch 29 1214 ⟨10079482195791052800,5055815303934778383,[1213, 31, 11]⟩ [1279] (by decide +kernel) ⟨branch128, True.intro⟩

private theorem branch130 : fastAudit 30 ⟨8236281991947878400,4130513574772766181,[991, 607, 11]⟩ 992 = true :=
  @checkedBranch 29 992 ⟨8236281991947878400,4130513574772766181,[991, 607, 11]⟩ [] (by decide +kernel) True.intro

private theorem branch131 : fastAudit 31 ⟨8302703620915200,4168025807036091,[607, 31, 11]⟩ 608 = true :=
  @checkedBranch 30 608 ⟨8302703620915200,4168025807036091,[607, 31, 11]⟩ [1213, 991] (by decide +kernel) ⟨branch129, branch130, True.intro⟩

private theorem branch132 : fastAudit 28 ⟨3922582457223272214822912000,1964438596348389172375753389,[131071, 8191, 607, 439, 31]⟩ 131072 = true :=
  @checkedBranch 27 131072 ⟨3922582457223272214822912000,1964438596348389172375753389,[131071, 8191, 607, 439, 31]⟩ [] (by decide +kernel) True.intro

private theorem branch133 : fastAudit 29 ⟨29926929147516420096000,14987591430204920786259,[8191, 607, 439, 31]⟩ 8192 = true :=
  @checkedBranch 28 8192 ⟨29926929147516420096000,14987591430204920786259,[8191, 607, 439, 31]⟩ [131071] (by decide +kernel) ⟨branch132, True.intro⟩

private theorem branch134 : fastAudit 30 ⟨3653189593202688000,1829763329288843949,[607, 439, 31]⟩ 608 = true :=
  @checkedBranch 29 608 ⟨3653189593202688000,1829763329288843949,[607, 439, 31]⟩ [8191] (by decide +kernel) ⟨branch133, True.intro⟩

private theorem branch135 : fastAudit 31 ⟨6008535515136000,3014437115797107,[439, 31, 19]⟩ 440 = true :=
  @checkedBranch 30 440 ⟨6008535515136000,3014437115797107,[439, 31, 19]⟩ [607] (by decide +kernel) ⟨branch134, True.intro⟩

private theorem branch136 : fastAudit 32 ⟨13655762534400,6866599352613,[31, 19, 11]⟩ 32 = true :=
  @checkedBranch 31 32 ⟨13655762534400,6866599352613,[31, 19, 11]⟩ [607, 439] (by decide +kernel) ⟨branch131, branch135, True.intro⟩

private theorem branch137 : fastAudit 33 ⟨426742579200,221503204923,[19, 11]⟩ 20 = true :=
  @checkedBranch 32 20 ⟨426742579200,221503204923,[19, 11]⟩ [31] (by decide +kernel) ⟨branch136, True.intro⟩

private theorem branch138 : fastAudit 34 ⟨21337128960,11658063417,[11]⟩ 12 = true :=
  @checkedBranch 33 12 ⟨21337128960,11658063417,[11]⟩ [31, 19] (by decide +kernel) ⟨branch121, branch137, True.intro⟩

private theorem branch139 : fastAudit 35 ⟨1778094080,1059823947,[3]⟩ 4 = true :=
  @checkedBranch 34 4 ⟨1778094080,1059823947,[3]⟩ [19, 11] (by decide +kernel) ⟨branch111, branch138, True.intro⟩

theorem branch140 : fastAudit 36 ⟨444523520,353274649,[]⟩ 3 = true :=
  @checkedBranch 35 3 ⟨444523520,353274649,[]⟩ [3] (by decide +kernel) ⟨branch139, True.intro⟩

end
end

end Seed13Certificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  refine ⟨127, fun n hn hS he ha4 ha _ _ _ _ h3 _ => ?_⟩
  have := Seed13Certificate.fixed_core hn hS he ha4 h3 Seed13Certificate.branch140
  omega
