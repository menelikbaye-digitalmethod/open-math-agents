import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1

/-! Finite forest certificate closing the `w = 3` and `9 ∣ a` slice
(`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H1.R1.H3`) in the odd sole-`3^11`
branch. Since `9 ∣ a` with `a` odd, `2^9 + 1 = 513 = 27 * 19 ∣ 2^a + 1`, so `27 ∣ 2^a + 1` tightens
the residual 3-adic ledger from `3^8` to `3^6`, and the seed `19 ∈ Q` is fixed and closed (never
dividing `p + 1` for `p ∈ Q`), while `E1052Multiplicity.count_from_sources` with `w = 3` enforces
`¬ 243 ∣ succProd (selected X)`. The chunked forest certificate closes all 7619 states. -/

namespace Erdos1052ElevenW3NineCert

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow
   one_add_pow_dvd_of_odd_mul kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (budget_kernel3)

def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩

/-- Open members of `X`: excluding the binary seed `19` and any prime dividing `x + 1` for `x ∈ X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => decide (c ≠ 19) && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [hasFactor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

def selected (X : List ℕ) : List ℕ :=
  X.filter (fun q => q % 24 == 5 || q % 24 == 23 || X.any (fun x => (x + 1) % q == 0))

def closedOk (X : List ℕ) : Bool := succProd (selected X) % 243 == 0

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) || hasFactor F v

def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 6).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 6 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := decide (2 * 6561 * X.prod ≤ 8192 * succProd X)

def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 6 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 6 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 6 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 6 == 0 then 3
  else if (3 ^ 5 * succProd X) % 3 ^ 6 == 0 then 4
  else 5

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 262 + 1) * 8192 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 262 * 6561 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 8192 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 6561 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  no19 : ∀ p ∈ P, ¬ 19 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hm : 262 ≤ m
  extra : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → ¬ 243 ∣ succProd (selected X)

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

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
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (hc19 : c ≠ 19)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, hc19, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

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

theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hc19 : c ≠ 19 := fun h19 => C.no19 p hp (h19 ▸ hcp)
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX hc19 fun x hx hcx => ?_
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
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 6 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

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
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 6561 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 8192 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 6561 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 6561 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (8192 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (8192 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 8192 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 8192 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 6561 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 262 + 1) * 8192 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 262 * 6561 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 262) * (8192 / 6561) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 262) * (8192 / 6561) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 262 + 1) * 8192 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 262 * 6561 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp <;> ring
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
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hc19 : g q ≠ 19 := fun h19 => C.no19 q hqP (h19 ▸ (hg q).1)
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX hc19 fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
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
    ext x; rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 262 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 262) * (8192 / 6561) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) ≤ (1 + 1 / (2 : ℚ) ^ 262) * (8192 / 6561) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6561) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 262) * (8192 / 6561) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3, 5, 7, 13, 11, 17, 37, 23, 19, 43, 67, 47, 31, 113, 41, 29, 233, 173, 181, 137, 1103, 439, 71, 53, 73, 271, 1447, 83, 97, 151, 797, 59, 229, 761, 79, 521, 367, 211, 157, 149, 61, 197, 101, 131, 419, 421, 1129, 5197, 103, 13619, 2731, 227, 139, 1291, 379, 349]

def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 6).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 6 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

def chunkSearch (holes : List (List ℕ × List ℕ × ℕ)) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if (X, Y, N) ∈ holes then true
      else if closedOk X = true then true
      else if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && chunkSearch holes fuel X Y N'
        else decide (N ∉ X) && chunkSearch holes fuel (N :: X) Y N && chunkSearch holes fuel X (N :: Y) N

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      chunkSearch holes fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [chunkSearch] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hc : closedOk X = true
      · exact C.extra X hs.1 hs.2.1 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hc))
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            chunkSearch holes fuel X Y (advance X Y N) = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hc, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact chunk_sound C holes hh fuel X Y (advance X Y N) hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧ chunkSearch holes fuel (N :: X) Y N = true) ∧
            chunkSearch holes fuel X (N :: Y) N = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hc, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N hstep.1.2 (incl hs hy hstep.1.1)
        · exact chunk_sound C holes hh fuel X (N :: Y) N hstep.2 (excl hs hy)

-- Chunk 0: 333 search states, depth 24.
private def chunkX0 : List ℕ := [16381, 15607, 8191, 1951, 137, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY0 : List ℕ := [51511, 23563, 5503, 751, 547, 487, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked0 : chunkSearch [] 128 chunkX0 chunkY0 131071 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 131071 → False := by
  apply chunk_sound C [] ?_ 128 chunkX0 chunkY0 131071 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 1: 259 search states, depth 28.
private def chunkX1 : List ℕ := [1951, 137, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY1 : List ℕ := [751, 547, 487, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked1 : chunkSearch [(chunkX0, chunkY0, 131071)] 128 chunkX1 chunkY1 5503 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 5503 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 131071)] ?_ 128 chunkX1 chunkY1 5503 chunkChecked1
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
-- Chunk 2: 220 search states, depth 43.
private def chunkX2 : List ℕ := [733, 367, 257, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY2 : List ℕ := [751, 487, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked2 : chunkSearch [] 128 chunkX2 chunkY2 751 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 751 → False := by
  apply chunk_sound C [] ?_ 128 chunkX2 chunkY2 751 chunkChecked2
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 3: 267 search states, depth 36.
private def chunkX3 : List ℕ := [367, 257, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY3 : List ℕ := [733, 487, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked3 : chunkSearch [] 128 chunkX3 chunkY3 751 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 751 → False := by
  apply chunk_sound C [] ?_ 128 chunkX3 chunkY3 751 chunkChecked3
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 4: 263 search states, depth 26.
private def chunkX4 : List ℕ := [257, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY4 : List ℕ := [367, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked4 : chunkSearch [] 128 chunkX4 chunkY4 487 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 487 → False := by
  apply chunk_sound C [] ?_ 128 chunkX4 chunkY4 487 chunkChecked4
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 5: 220 search states, depth 34.
private def chunkX5 : List ℕ := [733, 367, 281, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY5 : List ℕ := [487, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked5 : chunkSearch [] 128 chunkX5 chunkY5 1123 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 1123 → False := by
  apply chunk_sound C [] ?_ 128 chunkX5 chunkY5 1123 chunkChecked5
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 6: 287 search states, depth 33.
private def chunkX6 : List ℕ := [252151, 131071, 8191, 733, 563, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY6 : List ℕ := [16381, 15583, 9007, 5503, 2251, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked6 : chunkSearch [] 128 chunkX6 chunkY6 262111 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 262111 → False := by
  apply chunk_sound C [] ?_ 128 chunkX6 chunkY6 262111 chunkChecked6
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 7: 344 search states, depth 26.
private def chunkX7 : List ℕ := [713941, 699007, 524287, 524221, 262111, 131071, 8191, 733, 563, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY7 : List ℕ := [1048573, 252151, 16381, 15583, 9007, 5503, 2251, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked7 : chunkSearch [] 128 chunkX7 chunkY7 4194271 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 4194271 → False := by
  apply chunk_sound C [] ?_ 128 chunkX7 chunkY7 4194271 chunkChecked7
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 8: 295 search states, depth 24.
private def chunkX8 : List ℕ := [524287, 524221, 262111, 131071, 8191, 733, 563, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY8 : List ℕ := [699007, 252151, 16381, 15583, 9007, 5503, 2251, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked8 : chunkSearch [] 128 chunkX8 chunkY8 713941 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 713941 → False := by
  apply chunk_sound C [] ?_ 128 chunkX8 chunkY8 713941 chunkChecked8
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 9: 302 search states, depth 20.
private def chunkX9 : List ℕ := [262111, 131071, 8191, 733, 563, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY9 : List ℕ := [252151, 16381, 15583, 9007, 5503, 2251, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked9 : chunkSearch [(chunkX7, chunkY7, 4194271), (chunkX8, chunkY8, 713941)] 128 chunkX9 chunkY9 524221 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 524221 → False := by
  apply chunk_sound C [(chunkX7, chunkY7, 4194271), (chunkX8, chunkY8, 713941)] ?_ 128 chunkX9 chunkY9 524221 chunkChecked9
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill7 C
  · exact chunkKill8 C
-- Chunk 10: 259 search states, depth 20.
private def chunkX10 : List ℕ := [8191, 733, 563, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY10 : List ℕ := [131071, 16381, 15583, 9007, 5503, 2251, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked10 : chunkSearch [] 128 chunkX10 chunkY10 252151 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 252151 → False := by
  apply chunk_sound C [] ?_ 128 chunkX10 chunkY10 252151 chunkChecked10
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 11: 220 search states, depth 29.
private def chunkX11 : List ℕ := [8191, 733, 563, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY11 : List ℕ := [15583, 9007, 5503, 2251, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked11 : chunkSearch [(chunkX6, chunkY6, 262111), (chunkX9, chunkY9, 524221), (chunkX10, chunkY10, 252151)] 128 chunkX11 chunkY11 16381 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 16381 → False := by
  apply chunk_sound C [(chunkX6, chunkY6, 262111), (chunkX9, chunkY9, 524221), (chunkX10, chunkY10, 252151)] ?_ 128 chunkX11 chunkY11 16381 chunkChecked11
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill6 C
  · exact chunkKill9 C
  · exact chunkKill10 C
-- Chunk 12: 293 search states, depth 29.
private def chunkX12 : List ℕ := [5503, 751, 733, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY12 : List ℕ := [5843, 4397, 4127, 2063, 1523, 1031, 761, 563, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked12 : chunkSearch [] 128 chunkX12 chunkY12 6007 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 6007 → False := by
  apply chunk_sound C [] ?_ 128 chunkX12 chunkY12 6007 chunkChecked12
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 13: 220 search states, depth 22.
private def chunkX13 : List ℕ := [751, 733, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY13 : List ℕ := [5503, 4397, 4127, 2063, 1523, 1031, 761, 563, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked13 : chunkSearch [] 128 chunkX13 chunkY13 5843 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 5843 → False := by
  apply chunk_sound C [] ?_ 128 chunkX13 chunkY13 5843 chunkChecked13
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 14: 245 search states, depth 38.
private def chunkX14 : List ℕ := [733, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY14 : List ℕ := [563, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked14 : chunkSearch [(chunkX12, chunkY12, 6007), (chunkX13, chunkY13, 5843)] 128 chunkX14 chunkY14 751 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 751 → False := by
  apply chunk_sound C [(chunkX12, chunkY12, 6007), (chunkX13, chunkY13, 5843)] ?_ 128 chunkX14 chunkY14 751 chunkChecked14
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill12 C
  · exact chunkKill13 C
-- Chunk 15: 288 search states, depth 28.
private def chunkX15 : List ℕ := [131071, 15583, 11743, 8191, 6007, 5503, 761, 751, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY15 : List ℕ := [16381, 733, 563, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked15 : chunkSearch [] 128 chunkX15 chunkY15 262111 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 262111 → False := by
  apply chunk_sound C [] ?_ 128 chunkX15 chunkY15 262111 chunkChecked15
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 16: 252 search states, depth 26.
private def chunkX16 : List ℕ := [5503, 761, 751, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY16 : List ℕ := [733, 563, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked16 : chunkSearch [(chunkX15, chunkY15, 262111)] 128 chunkX16 chunkY16 6007 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 6007 → False := by
  apply chunk_sound C [(chunkX15, chunkY15, 262111)] ?_ 128 chunkX16 chunkY16 6007 chunkChecked16
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  · exact chunkKill15 C
-- Chunk 17: 257 search states, depth 22.
private def chunkX17 : List ℕ := [751, 487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY17 : List ℕ := [1031, 761, 733, 563, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked17 : chunkSearch [] 128 chunkX17 chunkY17 1523 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 1523 → False := by
  apply chunk_sound C [] ?_ 128 chunkX17 chunkY17 1523 chunkChecked17
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 18: 236 search states, depth 25.
private def chunkX18 : List ℕ := [487, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY18 : List ℕ := [383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked18 : chunkSearch [(chunkX11, chunkY11, 16381), (chunkX14, chunkY14, 751), (chunkX16, chunkY16, 6007), (chunkX17, chunkY17, 1523)] 128 chunkX18 chunkY18 563 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 563 → False := by
  apply chunk_sound C [(chunkX11, chunkY11, 16381), (chunkX14, chunkY14, 751), (chunkX16, chunkY16, 6007), (chunkX17, chunkY17, 1523)] ?_ 128 chunkX18 chunkY18 563 chunkChecked18
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill11 C
  · exact chunkKill14 C
  · exact chunkKill16 C
  · exact chunkKill17 C
-- Chunk 19: 320 search states, depth 26.
private def chunkX19 : List ℕ := [751, 733, 367, 127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY19 : List ℕ := [563, 487, 383, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked19 : chunkSearch [] 128 chunkX19 chunkY19 761 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 761 → False := by
  apply chunk_sound C [] ?_ 128 chunkX19 chunkY19 761 chunkChecked19
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 20: 267 search states, depth 23.
private def chunkX20 : List ℕ := [127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY20 : List ℕ := [383, 367, 281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked20 : chunkSearch [] 128 chunkX20 chunkY20 487 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 487 → False := by
  apply chunk_sound C [] ?_ 128 chunkX20 chunkY20 487 chunkChecked20
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 21: 220 search states, depth 28.
private def chunkX21 : List ℕ := [127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY21 : List ℕ := [281, 257, 191, 137, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked21 : chunkSearch [(chunkX18, chunkY18, 563), (chunkX19, chunkY19, 761), (chunkX20, chunkY20, 487)] 128 chunkX21 chunkY21 367 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 367 → False := by
  apply chunk_sound C [(chunkX18, chunkY18, 563), (chunkX19, chunkY19, 761), (chunkX20, chunkY20, 487)] ?_ 128 chunkX21 chunkY21 367 chunkChecked21
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill18 C
  · exact chunkKill19 C
  · exact chunkKill20 C
-- Chunk 22: 278 search states, depth 30.
private def chunkX22 : List ℕ := [127, 61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY22 : List ℕ := [3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked22 : chunkSearch [(chunkX1, chunkY1, 5503), (chunkX2, chunkY2, 751), (chunkX3, chunkY3, 751), (chunkX4, chunkY4, 487), (chunkX5, chunkY5, 1123), (chunkX21, chunkY21, 367)] 128 chunkX22 chunkY22 137 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 137 → False := by
  apply chunk_sound C [(chunkX1, chunkY1, 5503), (chunkX2, chunkY2, 751), (chunkX3, chunkY3, 751), (chunkX4, chunkY4, 487), (chunkX5, chunkY5, 1123), (chunkX21, chunkY21, 367)] ?_ 128 chunkX22 chunkY22 137 chunkChecked22
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill1 C
  · exact chunkKill2 C
  · exact chunkKill3 C
  · exact chunkKill4 C
  · exact chunkKill5 C
  · exact chunkKill21 C
-- Chunk 23: 230 search states, depth 23.
private def chunkX23 : List ℕ := [61, 47, 43, 31, 23, 11, 19, 5]
private def chunkY23 : List ℕ := [127, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked23 : chunkSearch [] 128 chunkX23 chunkY23 137 = true := by
  decide +kernel
private theorem chunkKill23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX23 chunkY23 137 → False := by
  apply chunk_sound C [] ?_ 128 chunkX23 chunkY23 137 chunkChecked23
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 24: 260 search states, depth 19.
private def chunkX24 : List ℕ := [61, 43, 31, 23, 11, 19, 5]
private def chunkY24 : List ℕ := [71, 47, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked24 : chunkSearch [] 128 chunkX24 chunkY24 127 = true := by
  decide +kernel
private theorem chunkKill24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX24 chunkY24 127 → False := by
  apply chunk_sound C [] ?_ 128 chunkX24 chunkY24 127 chunkChecked24
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 25: 369 search states, depth 26.
private def chunkX25 : List ℕ := [31, 23, 11, 19, 5]
private def chunkY25 : List ℕ := [43, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked25 : chunkSearch [] 128 chunkX25 chunkY25 47 = true := by
  decide +kernel
private theorem chunkKill25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX25 chunkY25 47 → False := by
  apply chunk_sound C [] ?_ 128 chunkX25 chunkY25 47 chunkChecked25
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 26: 285 search states, depth 34.
private def chunkX26 : List ℕ := [23, 11, 19, 5]
private def chunkY26 : List ℕ := [3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked26 : chunkSearch [(chunkX22, chunkY22, 137), (chunkX23, chunkY23, 137), (chunkX24, chunkY24, 127), (chunkX25, chunkY25, 47)] 128 chunkX26 chunkY26 31 = true := by
  decide +kernel
private theorem chunkKill26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX26 chunkY26 31 → False := by
  apply chunk_sound C [(chunkX22, chunkY22, 137), (chunkX23, chunkY23, 137), (chunkX24, chunkY24, 127), (chunkX25, chunkY25, 47)] ?_ 128 chunkX26 chunkY26 31 chunkChecked26
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill22 C
  · exact chunkKill23 C
  · exact chunkKill24 C
  · exact chunkKill25 C
-- Chunk 27: 222 search states, depth 17.
private def chunkX27 : List ℕ := [31, 11, 19, 5]
private def chunkY27 : List ℕ := [23, 3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked27 : chunkSearch [] 128 chunkX27 chunkY27 43 = true := by
  decide +kernel
private theorem chunkKill27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX27 chunkY27 43 → False := by
  apply chunk_sound C [] ?_ 128 chunkX27 chunkY27 43 chunkChecked27
  exact fun _ _ _ h => (List.not_mem_nil h).elim
-- Chunk 28: 136 search states, depth 19.
private def chunkX28 : List ℕ := [19, 5]
private def chunkY28 : List ℕ := [3, 7, 17, 67, 83, 331, 661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked28 : chunkSearch [(chunkX26, chunkY26, 31), (chunkX27, chunkY27, 43)] 128 chunkX28 chunkY28 3 = true := by
  decide +kernel
private theorem chunkKill28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX28 chunkY28 3 → False := by
  apply chunk_sound C [(chunkX26, chunkY26, 31), (chunkX27, chunkY27, 43)] ?_ 128 chunkX28 chunkY28 3 chunkChecked28
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill26 C
  · exact chunkKill27 C

theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h19 : 19 ∈ P) (h5 : 5 ∈ P)
    (hExcluded : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P) : False := by
  apply chunkKill28 C
  change St P [19, 5] [3, 7, 17, 67, 83, 331, 661] 3
  refine ⟨?_, by decide, hExcluded, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h19
    · exact h5
  · intro p hp hp3
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

theorem reserve_bound {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1)
    (hw : 3 ≤ (m.primeFactorsList.filter (fun p => p % 3 = 0)).length +
      (m.primeFactorsList.filter (fun p => p % 3 = 2)).length)
    (hTP : T ⊆ P) (h17T : 17 ∉ T) (h83T : 83 ∉ T)
    (hTseed : ∀ q ∈ T, ¬ q ∣ 2 ^ m + 1) :
    ¬ 243 ∣ ∏ q ∈ T, (q + 1) := by
  classical
  intro hd
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have h67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 h67 (by norm_num)
  have h331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 h661 (by norm_num)
  have h83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 h331 (by norm_num)
  have h17seed : ¬ 17 ∣ 2 ^ m + 1 := fun h =>
    S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) h 67 h67 (by norm_num)
  have h83seed : ¬ 83 ∣ 2 ^ m + 1 := fun h =>
    S4 83 (by norm_num) (by norm_num) (hnz (by norm_num)) h 331 h331 (by norm_num)
  have hdis : Disjoint ({17, 83} : Finset ℕ) T := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h17T hT
    · exact h83T hT
  have hCP : ({17, 83} : Finset ℕ) ∪ T ⊆ P := by
    refine Finset.union_subset ?_ hTP
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h17 h83
  have hCseed : ∀ q ∈ ({17, 83} : Finset ℕ) ∪ T, ¬ q ∣ 2 ^ m + 1 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact h17seed
      · exact h83seed
    · exact hTseed q hq
  have hres : 3 ^ 8 ∣ ∏ q ∈ ({17, 83} : Finset ℕ) ∪ T, (q + 1) := by
    rw [Finset.prod_union hdis]
    have hf : 3 ^ 3 ∣ ∏ q ∈ ({17, 83} : Finset ℕ), (q + 1) := by norm_num
    rw [show (3 : ℕ) ^ 8 = 3 ^ 3 * 243 by norm_num]
    exact Nat.mul_dvd_mul hf hd
  have not_two : ¬ 2 ∣ 2 ^ m + 1 := by
    have hd2 : 2 ∣ 2 ^ m := dvd_pow_self _ (by omega : m ≠ 0)
    omega
  have hh := E1052Multiplicity.count_from_sources m 11 8 P (({17, 83} : Finset ℕ) ∪ T) hm
    (fun q pr res hdq => S5 q pr
      (by rintro rfl; exact not_two ((dvd_mul_right 2 2).trans hdq))
      (hnz (by omega)) hdq)
    (fun q pr hdq res => S2 q pr (by rintro rfl; exact not_two hdq)
      (hnz (by omega)) hdq)
    hCP hCseed hres (fun S hSP hdiv => budget_kernel3 hP h3P E hSP hdiv)
  omega

def fixedPrimes : Finset ℕ := {7, 17, 67, 83, 331, 661}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 177148 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 177147 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 177147 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 11) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP hK E
  have h67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by simp) 67 h67 (by norm_num)
  have h331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (by simp) 661 h661 (by norm_num)
  have h83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (by simp) 331 h331 (by norm_num)
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by simp) 83 h83 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 177148 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 177147 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 4096 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 6561 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 180778493952 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 144786913369 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem seed513_of_nine {a : ℕ} (ha : a % 2 = 1) (h9 : 9 ∣ a) : 513 ∣ 2 ^ a + 1 := by
  obtain ⟨u, hu⟩ := h9
  have hu2 : u % 2 = 1 := by omega
  have hrem : a % (2 * 9) = 9 := by
    rw [hu]; omega
  have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9) hrem
  norm_num at hd
  simpa [add_comm] using hd

theorem residual_normalize_nine {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (h9 : 9 ∣ a) (ha12 : 12 ≤ a)
    (E : (2 ^ a + 1) * 4096 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 6561 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 12 + d ∧ 2 ^ a + 1 = 27 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 243) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha12
  have h27 : 27 ∣ 2 ^ a + 1 := (by decide : 27 ∣ 513).trans (seed513_of_nine ha h9)
  obtain ⟨t, ht⟩ := h27
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 12 = 4096 by norm_num] at E
  nlinarith only [E]

theorem residual_facts_nine {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (h9 : 9 ∣ a) (ha12 : 12 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 4096 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 6561 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ 6 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize_nine ha h9 ha12 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 243 → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3'
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 5 by simpa using h3'))
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 243) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact S6 c hc hc2 (by simp [hc2, hc3]) p hp
  · intro hd
    have hh : 3 ^ 6 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 5)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem residual_excluded {P : Finset ℕ} (h3 : 3 ∉ P) :
    ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3 hyP
  all_goals exact hyW (by simp [fixedPrimes])

theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1) (h9 : 9 ∣ a) (hm : 262 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P) (h5 : 5 ∈ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hw : 3 ≤ (a.primeFactorsList.filter (fun p => p % 3 = 0)).length +
      (a.primeFactorsList.filter (fun p => p % 3 = 2)).length) : False := by
  classical
  have E' : (2 ^ a + 1) * 177148 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 177147 * ∏ p ∈ P, p := by simpa using E
  have hW := fixed_forced hP E'
  let Q := P \ fixedPrimes
  have hQP : Q ⊆ P := Finset.sdiff_subset
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => hP q (hQP hq)
  have h3Q : 3 ∉ Q := fun h => h3 (hQP h)
  have EQ := fixed_cancel hW E'
  have E8192 : (2 ^ a + 1) * 8192 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 6561 * ∏ q ∈ Q, q := by
    dsimp [Q]; rw [pow_succ]; nlinarith only [EQ]
  obtain ⟨s1, s3, s6, led⟩ := residual_facts_nine ha h9 (by omega) hQ h3Q EQ
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, -, -, -, -⟩ := facts hP hK E
  have h19seed : 19 ∣ 2 ^ a + 1 := (by decide : 19 ∣ 513).trans (seed513_of_nine ha h9)
  have h19P : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (by simp) h19seed
  have hno19 : ∀ p ∈ Q, ¬ 19 ∣ p + 1 := fun p hp hd =>
    S4 19 (by norm_num) (by norm_num) (by simp) h19seed p (hQP hp) hd
  have hextra : ∀ X : List ℕ, (∀ x ∈ X, x ∈ Q) → X.Nodup →
      ¬ 243 ∣ succProd (selected X) := by
    intro X hX hXn
    let T := (selected X).toFinset
    have hTX : ∀ q ∈ T, q ∈ X := fun q hq =>
      (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have hTP : T ⊆ P := fun q hq => hQP (hX q (hTX q hq))
    have hTW : ∀ q ∈ T, q ∉ fixedPrimes := fun q hq =>
      (Finset.mem_sdiff.mp (hX q (hTX q hq))).2
    have hTseed : ∀ q ∈ T, ¬ q ∣ 2 ^ a + 1 := by
      intro q hq
      have hlist : q ∈ selected X := List.mem_toFinset.mp hq
      simp only [selected, List.mem_filter, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true] at hlist
      rcases hlist.2 with (h5q | h23q) | ⟨x, hx, hdx⟩
      · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2.no_residue_seed
          (hP q (hTP hq)).1 (Or.inl h5q) ha
      · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2.no_residue_seed
          (hP q (hTP hq)).1 (Or.inr h23q) ha
      · intro hseed
        have hq3 : q ≠ 3 := fun he => h3 (he ▸ hTP hq)
        exact S4 q (hP q (hTP hq)).1 (hP q (hTP hq)).2 (by simp [hq3])
          hseed x (hQP (hX x hx)) (Nat.dvd_of_mod_eq_zero hdx)
    have hbound := reserve_bound hP h3 E ha hw hTP
      (fun h => hTW 17 h (by simp [fixedPrimes]))
      (fun h => hTW 83 h (by simp [fixedPrimes])) hTseed
    have hn : (selected X).Nodup := hXn.filter _
    simpa only [T, succProd_eq hn] using hbound
  have C : Ctx Q a := ⟨hQ, E8192, s1, s3, s6, hno19, led, hm, hextra⟩
  apply forest_contradiction C
  · exact Finset.mem_sdiff.mpr ⟨h19P, by simp [fixedPrimes]⟩
  · exact Finset.mem_sdiff.mpr ⟨h5, by simp [fixedPrimes]⟩
  · exact residual_excluded h3

theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1.H3 := by
  classical
  intro n
  dsimp only
  intro h hiff he _ _ _ _ h5 hm ha _ _ hw h9
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hpow =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hpow⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [he, hval] at E
  apply excluded_branch ha h9 (by norm_num at hm ⊢; omega) hP (by simp) ?_ E (by omega)
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩⟩, by simp⟩

end Erdos1052ElevenW3NineCert

set_option maxHeartbeats 0 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1.H3 :=
  Erdos1052ElevenW3NineCert.main_proof
