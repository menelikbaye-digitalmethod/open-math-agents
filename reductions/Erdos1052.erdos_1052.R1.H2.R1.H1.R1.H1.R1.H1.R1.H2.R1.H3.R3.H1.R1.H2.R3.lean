import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
Removing a prime from a support with a successor ledger may leave its unique
consumer unpaid. Remove that consumer, continue upwards, and telescope the loss.
The six- and seven-unit inequalities are from @nocluetoday's PR #50413.
@epowell40's note 317721 reports an exponent-69 numerical seven-unit certificate.
The deletion here is a separate symbolic argument and uses no enumeration.
-/
namespace SevenSeedDeletion
open Finset

private lemma split_supplier {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (hne : r ≠ 547) :
    (∏ p ∈ S.erase 547, p) = r * (∏ p ∈ (S.erase r).erase 547, p) := by
  rw [erase_right_comm (s := S) (a := r) (b := 547)]
  exact (mul_prod_erase (S.erase 547) (fun p : ℕ => p) (mem_erase.mpr ⟨hne,hr⟩)).symm

private lemma split_succ {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) :
    (∏ p ∈ S, (p+1)) = (r+1)*(∏ p ∈ (S.erase r), (p+1)) :=
  (mul_prod_erase S (fun p : ℕ => p+1) hr).symm

private lemma split_ratio {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) :
    (∏ p ∈ S, (((p:ℚ)+1)/p)) = (((r:ℚ)+1)/r)*(∏ p ∈ (S.erase r), (((p:ℚ)+1)/p)) :=
  (mul_prod_erase S _ hr).symm

private lemma preserve_core {S : Finset ℕ} {r : ℕ} (h : ({5,7,23,137,547} : Finset ℕ) ⊆ S) (hr : 547 < r) :
    ({5,7,23,137,547} : Finset ℕ) ⊆ S.erase r := by
  intro x hx
  apply mem_erase.mpr
  refine ⟨?_,h hx⟩
  simp only [mem_insert,mem_singleton] at hx
  omega

private lemma nonneg_ratio (S : Finset ℕ) : 0 ≤ (∏ p ∈ S, (((p:ℚ)+1)/p)) :=
  prod_nonneg (fun p hp => by positivity)

private lemma remove_factor {S : Finset ℕ} {r k c : ℕ} (hr : r ∈ S) (hne : r ≠ 547)
    (hk : 0 < k) (used : k ∣ r+1)
    (ledger : (∏ p ∈ S, (p+1)) ∣ k * (c * (∏ p ∈ S.erase 547, p))) :
    (∏ p ∈ (S.erase r), (p+1)) ∣ r * (c * (∏ p ∈ (S.erase r).erase 547, p)) := by
  have h : k * (∏ p ∈ (S.erase r), (p+1)) ∣ (∏ p ∈ S, (p+1)) := by
    rw [split_succ hr]
    exact mul_dvd_mul_right used _
  apply Nat.dvd_of_mul_dvd_mul_left hk
  have h' := h.trans ledger
  rwa [split_supplier hr hne, mul_left_comm c r] at h'

/-- A missing supplier p accounts for a multiplicative loss of at most p/(p−1)
in the remaining support. This follows by induction on the support cardinality. -/
theorem discharge (S : Finset ℕ) (p c : ℕ) (pr : ∀ x ∈ S, x.Prime ∧ 3 < x)
    (base : ({5,7,23,137,547} : Finset ℕ) ⊆ S) (pp : p.Prime) (large : 547 < p)
    (ledger : (∏ p ∈ S, (p+1)) ∣ p * (c * (∏ p ∈ S.erase 547, p))) :
    ∃ T ⊆ S, ({5,7,23,137,547} : Finset ℕ) ⊆ T ∧ (∏ p ∈ T, (p+1)) ∣ c * (∏ p ∈ T.erase 547, p) ∧
      (∏ p ∈ S, (((p:ℚ)+1)/p)) ≤ ((p : ℚ)/(p-1)) * (∏ p ∈ T, (((p:ℚ)+1)/p)) := by
  classical
  by_cases used : ∃ r ∈ S, p ∣ r+1
  · obtain ⟨r, hr, hd⟩ := used
    have hpr := (pr r hr).1
    have gt := (pr r hr).2
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    have htwo : 2 ∣ r+1 := ⟨k+1,by omega⟩
    have cop := (Nat.coprime_primes Nat.prime_two pp).mpr (by omega : 2 ≠ p)
    have grow := Nat.le_of_dvd (by omega : 0 < r+1) (cop.mul_dvd_of_dvd_of_dvd htwo hd)
    have gr : 547 < r := by omega
    have sub := erase_subset r S
    obtain ⟨T, hT, hcore, newLedger, loss⟩ := discharge (S.erase r) r c
      (fun x hx => pr x (sub hx)) (preserve_core base gr) hpr gr
      (remove_factor hr (by omega) pp.pos hd ledger)
    refine ⟨T,hT.trans sub,hcore,newLedger,?_⟩
    have rpos : 0 < (r:ℚ) := by exact_mod_cast hpr.pos
    have ppos : 1 < (p:ℚ) := by exact_mod_cast pp.one_lt
    have rlarge : 1 < (r:ℚ) := by exact_mod_cast hpr.one_lt
    have edge : 2*(p:ℚ) ≤ r+1 := by exact_mod_cast grow
    rw [split_ratio hr]
    calc
      _ ≤ (((r:ℚ)+1)/r) * (((r:ℚ)/(r-1)) * (∏ p ∈ T, (((p:ℚ)+1)/p))) :=
        mul_le_mul_of_nonneg_left loss (by positivity)
      _ = (((r:ℚ)+1)/(r-1)) * (∏ p ∈ T, (((p:ℚ)+1)/p)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)) (nonneg_ratio T)
  · have cop : ((∏ p ∈ S, (p+1))).Coprime p := Nat.coprime_prod_left_iff.mpr
      (fun r hr => (pp.coprime_iff_not_dvd.mpr (fun hd => used ⟨r,hr,hd⟩)).symm)
    refine ⟨S,Subset.rfl,base,cop.dvd_of_dvd_mul_left ledger,?_⟩
    have hp : 1 < (p:ℚ) := by exact_mod_cast pp.one_lt
    have hge : (1:ℚ) ≤ p/(p-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    simpa using mul_le_mul_of_nonneg_right hge (nonneg_ratio S)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hr

/-- Deleting a seed that spends a three, and its successive consumers, yields
a six-unit support. The ratio changes by at most the explicit factor (q+1)/(q−1). -/
theorem delete_seed {P : Finset ℕ} {a q : ℕ} (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (base : ({5,7,23,137,547} : Finset ℕ) ⊆ P) (ledger : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * (∏ p ∈ P.erase 547, p))
    (hq : q ∈ P) (large : 547 < q) (three : 3 ∣ q+1) :
    ∃ T ⊆ P.erase q, ({5,7,23,137,547} : Finset ℕ) ⊆ T ∧ (∏ p ∈ T, (p+1)) ∣ 2^a * 3^6 * (∏ p ∈ T.erase 547, p) ∧
      (∏ p ∈ P, (((p:ℚ)+1)/p)) ≤ (((q:ℚ)+1)/(q-1)) * (∏ p ∈ T, (((p:ℚ)+1)/p)) := by
  have hqpr := (pr q hq).1
  have ledger' : (∏ p ∈ P, (p+1)) ∣ 3 * ((2^a*3^6) * (∏ p ∈ P.erase 547, p)) := by
    convert ledger using 1; ring
  have cut := remove_factor hq (by omega) (by decide : 0<3) three ledger'
  obtain ⟨T,hT,hbase,hdiv,hbound⟩ := discharge (P.erase q) q (2^a*3^6)
    (fun p hp => pr p (mem_of_mem_erase hp)) (preserve_core base large) hqpr large cut
  refine ⟨T,hT,hbase,hdiv,?_⟩
  have qpos : 0 < (q:ℚ) := by exact_mod_cast hqpr.pos
  rw [split_ratio hq]
  calc
    _ ≤ (((q:ℚ)+1)/q) * (((q:ℚ)/(q-1)) * (∏ p ∈ T, (((p:ℚ)+1)/p))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp

private lemma ratio_lt_iff {S : Finset ℕ} (pos : ∀ p ∈ S, 0 < p) (l r : ℕ) :
    (l:ℚ)*(∏ p ∈ S, (((p:ℚ)+1)/p)) < r ↔ l*(∏ p ∈ S, (p+1)) < r*∏ p ∈ S, p := by
  have hp : (0:ℚ) < ∏ p ∈ S, (p:ℚ) := prod_pos fun p hp => by exact_mod_cast pos p hp
  rw [prod_div_distrib, ←mul_div_assoc, div_lt_iff₀ hp]
  rw [← Nat.cast_prod, ← Nat.cast_mul]
  norm_cast

private lemma ratio_mono {S T : Finset ℕ} (sub : T ⊆ S) (pos : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ T, (((p:ℚ)+1)/p)) ≤ (∏ p ∈ S, (((p:ℚ)+1)/p)) :=
  prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity) (fun p hp _ => by
    have h : (0:ℚ) < p := by exact_mod_cast pos p hp
    rw [le_div_iff₀ h]
    linarith)

/-- If the seven-unit inequality fails with q at least 2^70+2, the six-unit
support obtained by deleting its consumers fails even the exponent-69 gap. -/
theorem high_seed_counterexample {P : Finset ℕ} {q a : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) (base : ({5,7,23,137,547} : Finset ℕ) ⊆ P)
    (ledger : (∏ p ∈ P, (p+1)) ∣ 2^a*3^7*(∏ p ∈ P.erase 547, p))
    (hq : q ∈ P) (large : 2^70+2 ≤ q) (three : 3 ∣ q+1)
    (below : 2188*(∏ p ∈ P, (p+1)) < 4374*∏ p ∈ P,p)
    (near : 2^256*4374*(∏ p ∈ P,p) ≤ (2^256+1)*2188*(∏ p ∈ P, (p+1))) :
    ∃ T ⊆ P.erase q, ({5,7,23,137,547} : Finset ℕ) ⊆ T ∧ (∏ p ∈ T, (p+1)) ∣ 2^a*3^6*(∏ p ∈ T.erase 547, p) ∧
      2188*(∏ p ∈ T, (p+1)) < 4374*∏ p ∈ T,p ∧
      2^69*4374*(∏ p ∈ T,p) ≤ (2^69+1)*2188*(∏ p ∈ T, (p+1)) := by
  have bound : 547 < q := by norm_num at large; omega
  obtain ⟨T,hT,hbase,hdiv,loss⟩ := delete_seed pr base ledger hq bound three
  have sub : T ⊆ P := hT.trans (erase_subset q P)
  have ppos : ∀ p ∈ P, 0 < p := fun p hp => (pr p hp).1.pos
  have tpos : ∀ p ∈ T, 0 < p := fun p hp => ppos p (sub hp)
  have hbelow := (ratio_lt_iff ppos 2188 4374).mpr below
  refine ⟨T,hT,hbase,hdiv,(ratio_lt_iff tpos 2188 4374).mp ?_,?_⟩
  · have hmono := ratio_mono sub ppos
    push_cast at hbelow ⊢
    linarith
  · by_contra! sixgap
    have h6 := (ratio_lt_iff tpos ((2^69+1)*2188) (2^69*4374)).mpr sixgap
    apply (not_lt_of_ge near) ((ratio_lt_iff ppos ((2^256+1)*2188) (2^256*4374)).mp ?_)
    have hq' : (1180591620717411303426:ℚ) ≤ (q:ℚ) := by exact_mod_cast large
    have qpos : 0 < (q:ℚ)-1 := by linarith only [hq']
    have coef : (((q:ℚ)+1)/(q-1)) ≤
        ((2^69+1)*2^256:ℚ)/(2^69*(2^256+1)) := by
      apply (div_le_div_iff₀ qpos (by positivity)).mpr
      norm_num
      linarith only [hq']
    have ratioBound := loss.trans (mul_le_mul_of_nonneg_right coef (nonneg_ratio T))
    norm_num at ratioBound h6 ⊢
    linarith

end SevenSeedDeletion


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3

/-- Absolute lower bound for a Fermat divisor in the seven-factor ledger. -/
def H1 : Prop := ∀ (P : Finset ℕ) (a q t : ℕ),
  (∀ p ∈ P, p.Prime) → 137 ∈ P →
  (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p →
  q ∈ P → q%3=2 → q%2097152=1 → 20 ≤ t → q ∣ 2^(2^t)+1 → 2^38 < q

/-- The support after removing the seed and all its successive consumers. -/
def H2 : Prop := ∀ (T : Finset ℕ) (a : ℕ),
  (∀ p ∈ T, p.Prime ∧ 3 < p) → ({5,7,23,137,547} : Finset ℕ) ⊆ T →
  (∏ p ∈ T, (p+1)) ∣ 2^a * 3^6 * ∏ p ∈ T.erase 547, p →
  2188 * (∏ p ∈ T, (p+1)) < 4374 * ∏ p ∈ T, p →
  (2^69+1)*2188*(∏ p ∈ T, (p+1)) < 2^69*4374*∏ p ∈ T, p

/-- The residual seven-factor problem with both ends of the seed window fixed. -/
def H3 : Prop := ∀ (P : Finset ℕ) (a q t : ℕ),
  (∀ p ∈ P, p.Prime ∧ 3 < p) → ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p →
  q ∈ P → 2^38 < q → q < 2^70 → q%3=2 → q%2097152=1 →
  20 ≤ t → t ≤ 68 → q ∣ 2^(2^t)+1 →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

private theorem medium_bounds {q t : ℕ} (prime : q.Prime) (gt : 2 < q) (phase : q%2097152=1)
    (small : q < 2^70+2) (fermat : q ∣ 2^(2^t)+1) : q < 2^70 ∧ t ≤ 68 := by
  have n₀ : q ≠ 2^70 := fun eq => (by decide : ¬(2^70 : ℕ)%2097152=1) (eq ▸ phase)
  have n₁ : q ≠ 2^70+1 := by
    rintro rfl
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp (by decide : 5 ∣ 2^70+1)
    exact (by decide : (5:ℕ) ≠ 2^70+1) eq
  have cap : q < 2^70 := by omega
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt prime gt.ne' fermat
  have pos : 1 ≤ k := by
    by_contra! h
    have e : k=0 := Nat.lt_one_iff.mp h
    simp [e] at hk
    omega
  have scale : 2^(t+1) ≤ k*2^(t+1) := by simpa using Nat.mul_le_mul_right (2^(t+1)) pos
  refine ⟨cap,?_⟩
  by_contra! h
  have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 70 ≤ t+1 by omega)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  rintro floor six window P pr base ⟨a, ledger⟩ ⟨q,hq,_,three,phase,t,level,_,fermat⟩ below
  have pq := (pr q hq).1
  have lower := floor P a q t (fun p hp => (pr p hp).1) (base (by decide)) ledger hq three phase level fermat
  by_cases large : 2^70+2 ≤ q
  · by_contra! near
    obtain ⟨T,hT,anchors,divides,lt,ge⟩ :=
      SevenSeedDeletion.high_seed_counterexample pr base ledger hq large (by omega) below near
    exact ge.not_gt (six T a (fun p hp => pr p (Finset.mem_of_mem_erase (hT hp))) anchors divides lt)
  · obtain ⟨cap,bound⟩ := medium_bounds pq (lt_trans (by decide : 2 < 3) (pr q hq).2) phase
      (lt_of_not_ge large) fermat
    exact window P a q t pr base ledger hq lower cap three phase level bound fermat below

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3
