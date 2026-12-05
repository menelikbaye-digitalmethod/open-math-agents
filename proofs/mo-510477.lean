import OMAStatements.S_mo_510477
import Mathlib

namespace OMA.S_mo_510477

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ Even n.primeFactorsList.sum

private lemma P_sq {m : ℕ} (hm : 2 ≤ m) : P (m * m) := by
  refine ⟨by nlinarith, ?_⟩
  have hperm := Nat.perm_primeFactorsList_mul (by omega : m ≠ 0) (by omega : m ≠ 0)
  rw [hperm.sum_eq, List.sum_append]
  exact ⟨m.primeFactorsList.sum, rfl⟩

private lemma P_infinite : {n : ℕ | P n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  refine ⟨(N + 2) * (N + 2), P_sq (by omega), by nlinarith⟩

private lemma evenSopfr_mem (i : ℕ) : P (evenSopfr i) :=
  Nat.nth_mem_of_infinite P_infinite i

private lemma evenSopfr_strictMono : StrictMono evenSopfr :=
  Nat.nth_strictMono P_infinite

private lemma evenSopfr_count {m : ℕ} (hm : P m) : evenSopfr (Nat.count P m) = m := by
  unfold evenSopfr
  exact Nat.nth_count hm

private lemma evenSopfr_succ_le {i m : ℕ} (hm : P m) (hlt : evenSopfr i < m) :
    evenSopfr (i + 1) ≤ m := by
  have hcount : evenSopfr (Nat.count P m) = m := evenSopfr_count hm
  have hij : i < Nat.count P m := by
    rw [← evenSopfr_strictMono.lt_iff_lt, hcount]
    exact hlt
  calc evenSopfr (i + 1) ≤ evenSopfr (Nat.count P m) := evenSopfr_strictMono.monotone hij
    _ = m := hcount

private lemma evenSopfr_linear_bound (i : ℕ) : evenSopfr i ≤ 9 * i + 12 := by
  let f : ℕ → ℕ := fun k =>
    if Even (3 * k + 4).primeFactorsList.sum then 3 * k + 4 else 3 * (3 * k + 4)
  have h3pf : (3 : ℕ).primeFactorsList = [3] := Nat.primeFactorsList_prime (by decide)
  have hfP : ∀ k, P (f k) := by
    intro k
    dsimp only [f]
    split_ifs with he
    · exact ⟨by omega, he⟩
    · refine ⟨by omega, ?_⟩
      have hperm := Nat.perm_primeFactorsList_mul (by omega : 3 ≠ 0) (by omega : 3 * k + 4 ≠ 0)
      rw [hperm.sum_eq, List.sum_append, h3pf]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      have hodd : Odd (3 * k + 4).primeFactorsList.sum := Nat.not_even_iff_odd.mp he
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r + 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab <;> omega
  have hfle : ∀ k, f k ≤ 9 * k + 12 := by
    intro k; dsimp only [f]; split_ifs <;> omega
  by_contra hgt
  have hgt' : 9 * i + 12 < evenSopfr i := Nat.lt_of_not_ge hgt
  let S : Finset ℕ := (Finset.range (i + 1)).image f
  have hScard : S.card = i + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hSsub : S.image (Nat.count P) ⊆ Finset.range i := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨x, hxS, rfl⟩ := hj
    rw [Finset.mem_image] at hxS
    obtain ⟨k, hk, rfl⟩ := hxS
    rw [Finset.mem_range] at hk ⊢
    have hlt : f k < evenSopfr i := lt_of_le_of_lt (le_trans (hfle k) (by omega)) hgt'
    rw [← evenSopfr_strictMono.lt_iff_lt, evenSopfr_count (hfP k)]
    exact hlt
  have hcount_inj : Set.InjOn (Nat.count P) (S : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨kx, -, rfl⟩ := hx
    obtain ⟨ky, -, rfl⟩ := hy
    have := congrArg evenSopfr hxy
    rwa [evenSopfr_count (hfP kx), evenSopfr_count (hfP ky)] at this
  have hle := Finset.card_le_card hSsub
  rw [Finset.card_image_of_injOn hcount_inj, hScard, Finset.card_range] at hle
  omega

private lemma gap_sq_le {i p : ℕ} (hgap : gap i = p) : (p - 1) ^ 2 ≤ 4 * evenSopfr i := by
  set a := evenSopfr i with ha
  have ha2 : 2 ≤ a := (evenSopfr_mem i).1
  set s := Nat.sqrt a
  have hs1 : 1 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hlt : a < (s + 1) * (s + 1) := Nat.lt_succ_sqrt a
  have hnext : evenSopfr (i + 1) ≤ (s + 1) * (s + 1) :=
    evenSopfr_succ_le (P_sq (by omega)) hlt
  have hsq_le : s * s ≤ a := Nat.sqrt_le a
  have hle_a : a ≤ evenSopfr (i + 1) := (evenSopfr_strictMono (Nat.lt_succ_self i)).le
  have hadd : a + p = evenSopfr (i + 1) := by
    have : evenSopfr (i + 1) - a = p := hgap
    omega
  have hp : p ≤ 2 * s + 1 := by nlinarith
  have hp1 : p - 1 ≤ 2 * s := by omega
  calc (p - 1) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hp1 2
    _ = 4 * (s * s) := by ring
    _ ≤ 4 * a := Nat.mul_le_mul_left 4 hsq_le

private theorem p_disproof :
    ¬ (∃ C : ℕ, ∀ p : ℕ, p.Prime → (∃ i : ℕ, gap i = p) ∧ debt p ≤ C) := by
  rintro ⟨C, hC⟩
  have hsup : ∀ n : ℕ, ((Finset.range n).filter Nat.Prime).sup firstGap ≤ C * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sup_insert, sup_le_iff]
        refine ⟨?_, le_trans ih (by nlinarith)⟩
        have hdebt : firstGap n - ((Finset.range n).filter Nat.Prime).sup firstGap ≤ C :=
          (hC n hp).2
        have hmul : C * n + C = C * (n + 1) := by ring
        omega
      · exact le_trans ih (by nlinarith)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (36 * C + 100)
  have hex : ∃ i : ℕ, gap i = p := (hC p hp).1
  have hgap : gap (firstGap p) = p := Nat.sInf_mem hex
  have hfg_le : firstGap p ≤ C * (p + 1) := by
    have hmem : p ∈ (Finset.range (p + 1)).filter Nat.Prime := by
      simp [hp]
    exact le_trans (Finset.le_sup (f := firstGap) hmem) (hsup (p + 1))
  have hlin : evenSopfr (firstGap p) ≤ 9 * firstGap p + 12 := evenSopfr_linear_bound (firstGap p)
  have hquad : (p - 1) ^ 2 ≤ 4 * evenSopfr (firstGap p) := gap_sq_le hgap
  set q := p - 1
  have hpq : p = q + 1 := by omega
  have hfg_le' : firstGap p ≤ C * (q + 2) := by
    have : p + 1 = q + 2 := by omega
    rwa [this] at hfg_le
  have hqge : 36 * C + 99 ≤ q := by omega
  nlinarith

end OMA.S_mo_510477

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510477.main) := OMA.S_mo_510477.p_disproof
