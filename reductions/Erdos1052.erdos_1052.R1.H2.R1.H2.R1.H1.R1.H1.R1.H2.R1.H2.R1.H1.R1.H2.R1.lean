import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! For the compulsory large factor of the sixth Fermat number, eliminate each
small 2-adic exponent class or show that an additional, explicitly named prime
must occur at least twice. With just two repeated odd primes this also restricts
every odd prime divisor of the large component and its multiplicity.
The component divisibility and small-prime gap lemmas are from the parent. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem supplier_residue {p z e t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (he : 2^t ∣ e) (hd : p ∣ z^e+1) : 2^(t+1) ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  let x := (z : ZMod p)^k
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hneg : x^(2^t) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [x, ← pow_mul, Nat.mul_comm] using h0
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hd2)
  have hne : x^(2^t) ≠ 1 := by
    rw [hneg]
    intro heq
    apply htwo
    linear_combination -heq
  have hone : x^(2^(t+1)) = 1 := by rw [pow_succ, pow_mul, hneg]; norm_num
  have hord : orderOf x = 2^(t+1) := orderOf_eq_prime_pow hne hone
  have hx : x ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by positivity)] at hone
    exact zero_ne_one hone
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx

private theorem simple_step {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (once : ¬ p^2 ∣ n)
    (hq : q.Coprime 2) (edge : q ∣ p+1) : q ∣ n := by
  have lo := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have hi := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr once
  have e : n.factorization p = 1 := by omega
  apply component_divisor hn hp hpn hq
  simpa [e] using edge

/-- If the compulsory Fermat prime has exponent indivisible by 128, one of four
explicit additional primes must occur at least twice. -/
theorem large_seed_alternative {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (large : 67280421310721 ∣ n)
    (gap : ∀ p ∈ ([109,13,17,449,227,257] : List ℕ), ¬p ∣ n) :
    128 ∣ n.factorization 67280421310721 ∨
    ∃ p ∈ ([476401,238201,119101,310081] : List ℕ), p^2 ∣ n := by
  classical
  by_contra! h
  have block {d q : ℕ} (odd : q.Coprime 2) (edge : q ∣ 67280421310721^d+1)
      (bad : ¬q ∣ n) : n.factorization 67280421310721 % (2*d) ≠ d :=
    excluded_residue hn prime_67280421310721 large odd edge bad
  have fresh {p : ℕ} (m : p ∈ ([476401,238201,119101,310081] : List ℕ)) := h.2 p m
  have no476401 : ¬476401 ∣ n := by
    intro u
    have v := simple_step hn (by norm_num : Nat.Prime 476401) u (fresh (by decide)) (q:=238201) (by decide) (by decide)
    have w := simple_step hn (by norm_num : Nat.Prime 238201) v (fresh (by decide)) (q:=119101) (by decide) (by decide)
    exact gap 17 (by decide) (simple_step hn (by norm_num) w (fresh (by decide)) (by decide) (by decide))
  have no310081 : ¬310081 ∣ n := fun u =>
    gap 227 (by decide) (simple_step hn (by norm_num) u (fresh (by decide)) (by decide) (by decide))
  have x2 := lift_power_of_two (by decide : 0 < 1) (one_dvd _) (block (d:=1) (q:=109) (by decide) (by decide) (gap 109 (by decide)))
  have x4 := lift_power_of_two (by decide : 0 < 2) x2 (block (d:=2) (q:=13) (by decide) (by decide) (gap 13 (by decide)))
  have x8 := lift_power_of_two (by decide : 0 < 4) x4 (block (d:=4) (q:=17) (by decide) (by decide) (gap 17 (by decide)))
  have x16 := lift_power_of_two (by decide : 0 < 8) x8 (block (d:=8) (q:=476401) (by decide) (by decide) no476401)
  have x32 := lift_power_of_two (by decide : 0 < 16) x16 (block (d:=16) (q:=449) (by decide) (by decide) (gap 449 (by decide)))
  have x64 := lift_power_of_two (by decide : 0 < 32) x32 (block (d:=32) (q:=310081) (by decide) (by decide) no310081)
  have x128 := lift_power_of_two (by decide : 0 < 64) x64 (block (d:=64) (q:=257) (by decide) (by decide) (gap 257 (by decide)))
  exact h.1 x128

theorem double_secondary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (secondary : 137089 ∣ n) (ex : n.factorization 137089 % 64 = 32)
    (gap1 : ¬4729 ∣ n) (gap2 : ¬1123 ∣ n) :
    85121^2 ∣ n ∧ 168449^2 ∣ n := by
  have supplier {q : ℕ} (hc : q.Coprime 2) (hd : q ∣ 137089^32+1) : q ∣ n :=
    required_divisor hn (by norm_num) secondary hc hd ex
  constructor
  · by_contra hs
    exact gap1 (simple_step hn (by norm_num : Nat.Prime 85121)
      (supplier (by decide) (by decide)) hs (by decide) (by decide))
  · by_contra hs
    exact gap2 (simple_step hn (by norm_num : Nat.Prime 168449)
      (supplier (by decide) (by decide)) hs (by decide) (by decide))

theorem large_seed_suppliers {p e : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (he : 128 ∣ e) (h : p ∣ 67280421310721^e+1) : 256 ∣ p-1 :=
  supplier_residue (t:=7) hp h2 he h


theorem pair_consequences {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933 ∨ q = 19423)
    (hlarge : 67280421310721^8 ∣ n) (hsmall : 274177^8 ∣ n ∨ 137089^8 ∣ n)
    (hcard : S.card = 2) :
    128 ∣ n.factorization 67280421310721 ∧
    ∀ p : ℕ, p.Prime → 2 < p → p ∣ 67280421310721^n.factorization 67280421310721+1 →
      256 ∣ p-1 ∧ 49468 ≤ p ∧ (p ≠ 274177 → ¬p^2 ∣ n) := by
  have g {q : ℕ} (hp : q.Prime) (hlo : q < 25000)
      (out : q ∉ ([2,3,5,7,19,31,223,607,3967,7933,19423] : List ℕ)) :=
    prime_gap hS hge hgap hp hlo out
  have gap : ∀ q ∈ ([109,13,17,449,227,257] : List ℕ), ¬q ∣ n := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact g (by norm_num) (by decide) (by decide)
  have mem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p^8 ∣ n) : p ∈ S :=
    (hS p).mpr ⟨hp,h2,Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2 ≤ 8) hd⟩
  have mL := mem prime_67280421310721 (by decide) hlarge
  have ld := (dvd_pow_self 67280421310721 (by decide : 8 ≠ 0)).trans hlarge
  have exhaust {r : ℕ} (mr : r ∈ S) (hr : r ≠ 67280421310721) :
      S = {r,67280421310721} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with eq | h
      · exact eq ▸ mr
      · exact (Finset.mem_singleton.mp h) ▸ mL
    · simp [hr,hcard]
  have classification {p : ℕ} (mp : p ∈ S) : p = 274177 ∨ p = 137089 ∨ p = 67280421310721 := by
    rcases hsmall with h|h
    · rw [exhaust (mem (by norm_num) (by decide) h) (by decide)] at mp
      simp only [Finset.mem_insert,Finset.mem_singleton] at mp
      tauto
    · rw [exhaust (mem (by norm_num) (by decide) h) (by decide)] at mp
      simp only [Finset.mem_insert,Finset.mem_singleton] at mp
      tauto
  have he : 128 ∣ n.factorization 67280421310721 := by
    have impossible {p : ℕ} (hp : p.Prime) (odd : p ≠ 2)
        (out : ¬(p = 274177 ∨ p = 137089 ∨ p = 67280421310721)) (sq : p^2 ∣ n) : False :=
      out (classification ((hS p).mpr ⟨hp,odd,sq⟩))
    rcases large_seed_alternative hn ld gap with h|⟨p,m,sq⟩
    · exact h
    · exfalso
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl <;> exact impossible (by norm_num) (by decide) (by decide) sq
  refine ⟨he,?_⟩
  intro p hp h2 hd
  have hr := large_seed_suppliers hp h2 he hd
  have hnq : p ∣ n := component_divisor hn prime_67280421310721 ld
    (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0<2) h)) h2)) hd
  have simple (diff : p ≠ 274177) : ¬p^2 ∣ n := by
    intro sq
    rcases classification ((hS _).mpr ⟨hp,Nat.ne_of_gt h2,sq⟩) with eq|eq|eq
    · contradiction
    · subst p
      exact (by decide : ¬256 ∣ 137089-1) hr
    · subst p
      have pos := prime_67280421310721.factorization_pos_of_dvd hn.2.ne' ld
      have base := dvd_pow_self 67280421310721 (Nat.ne_of_gt pos)
      have bad : 67280421310721 ∣ 1 := (Nat.dvd_add_iff_right base).mpr hd
      exact (by decide : ¬67280421310721 ∣ 1) bad
  refine ⟨hr,?_,simple⟩
  by_contra! hlo
  have diff : p ≠ 274177 := fun eq => by subst p; exact (by decide : ¬274177 < 49468) hlo
  have small := hgap p hp hnq (simple diff) hlo
  clear * - hr small
  omega


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n → (274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) → 2 ≤ S.card →
    (∀ d ∈ ([3,13,23,31] : List ℕ), ¬ d ∣ padicValNat 2 n / 64) →
    S.card = 2 → 128 ∣ n.factorization 67280421310721 →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ 67280421310721^n.factorization 67280421310721+1 →
      256 ∣ p-1 ∧ 49468 ≤ p ∧ (p ≠ 274177 → ¬p^2 ∣ n)) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n → (274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) → 2 ≤ S.card →
    (∀ d ∈ ([3,13,23,31] : List ℕ), ¬ d ∣ padicValNat 2 n / 64) →
    3 ≤ S.card →
    ((∃ p ∈ ([476401,238201,119101,310081] : List ℕ), p^2 ∣ n) ∨
      (128 ∣ n.factorization 67280421310721 ∧
       ∀ p : ℕ, p.Prime → 2 < p → p ∣ 67280421310721^n.factorization 67280421310721+1 → 256 ∣ p-1)) →
    (137089 ∣ n → n.factorization 137089 % 64 = 32 → 85121^2 ∣ n ∧ 168449^2 ∣ n) →
    padicValNat 2 n ≤ A


set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm hw h4 h3 h5 h7 h19 hr h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap hm hL hsmall h2s hds
  by_cases pair : S.card = 2
  · obtain ⟨high,suppliers⟩ := pair_consequences hn hS hge hgap hL hsmall pair
    exact (hA n hn hns S hS hadm hw h4 h3 h5 h7 h19 hr h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap hm hL hsmall h2s hds pair high suppliers).trans (le_max_left _ _)
  have forbid : ∀ q ∈ ([109,13,17,449,227,257,4729,1123] : List ℕ), ¬q ∣ n := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact prime_gap hS hge hgap (by norm_num) (by decide) (by decide)
  have gap : ∀ q ∈ ([109,13,17,449,227,257] : List ℕ), ¬q ∣ n := by
    intro q hq
    exact forbid q ((by decide : ([109,13,17,449,227,257] : List ℕ) ⊆ [109,13,17,449,227,257,4729,1123]) hq)
  apply le_trans _ (le_max_right A B)
  apply hB n hn hns S hS hadm hw h4 h3 h5 h7 h19 hr h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap hm hL hsmall h2s hds (Nat.lt_of_le_of_ne h2s (Ne.symm pair))
  · rcases large_seed_alternative hn ((dvd_pow_self 67280421310721 (by decide : 8 ≠ 0)).trans hL) gap with high|found
    · exact Or.inr ⟨high,fun p hp h2 hd => large_seed_suppliers hp h2 high hd⟩
    · exact Or.inl found
  · exact fun hd he => double_secondary hn hd he (forbid 4729 (by decide)) (forbid 1123 (by decide))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
