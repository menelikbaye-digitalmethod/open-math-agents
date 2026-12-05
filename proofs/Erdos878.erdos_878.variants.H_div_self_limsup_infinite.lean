import FormalConjectures.ErdosProblems.«878»
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Fintype.Pigeonhole

/-!
Simultaneous approximate prime powers and double-counting lower bound for `Erdos878.H x / x`.
-/

open Finset Filter

theorem OMA.solution : type_of% @Erdos878.erdos_878.variants.H_div_self_limsup_infinite := by
  classical
  intro C
  have hrec : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ 64 * C < ∑ p ∈ S, (1 / p : ℝ) := by
    have hex : ∃ S : Finset Nat.Primes, 64 * C < ∑ p ∈ S, (1 / (p : ℕ) : ℝ) := by
      by_contra! h
      exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
    obtain ⟨S, hS⟩ := hex
    let e : Nat.Primes ↪ ℕ := Function.Embedding.subtype _
    exact ⟨S.map e, fun p hp => by obtain ⟨q, _, rfl⟩ := mem_map.mp hp; exact q.2, by rwa [sum_map]⟩
  obtain ⟨S, hS, hsum⟩ := hrec
  refine frequently_atTop.mpr fun n => ?_
  set L := n + S.sup id + 1
  let M := S.sup id + 1
  let bin (k : ℕ) (p : ↥S) : Fin M :=
    ⟨2 ^ k / p.1 ^ Nat.log p.1 (2 ^ k), by
      have hpow := Nat.lt_pow_succ_log_self (hS p p.2).one_lt (2 ^ k)
      rw [pow_succ] at hpow
      exact ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (hS p p.2).pos)).mpr (by simpa [mul_comm] using hpow)).trans_le
        ((le_sup (f := id) p.2).trans (Nat.le_succ _))⟩
  let N := Fintype.card (↥S → Fin M)
  obtain ⟨i, j, hij, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N + 1) => bin (L * i.1)) (by simp [N])
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hbox.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set u := L * i.1; set v := L * j.1; set y := 2 ^ (v - u)
  have huv : u + L ≤ v := by
    dsimp [u, v]; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
  have hLy : L ≤ y := (show L ≤ v - u by omega).trans Nat.lt_two_pow_self.le
  have hy0 : 0 < y := by omega
  have halign : ∀ p ∈ S, ∃ a : ℕ, p ^ a ≤ 2 * y ∧ y ≤ 2 * p ^ a := fun p hp => by
    have hp0 := (hS p hp).pos
    set c := Nat.log p (2 ^ u); set d := Nat.log p (2 ^ v); set a := d - c
    have hcd : c ≤ d := Nat.log_monotone (Nat.pow_le_pow_right (by decide) (by omega))
    have h2v : 2 ^ v = 2 ^ u * y := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpd : p ^ d = p ^ c * p ^ a := by rw [← pow_add, Nat.add_sub_of_le hcd]
    have he : 2 ^ u / p ^ c = (2 ^ u * y) / (p ^ c * p ^ a) := by
      rw [← h2v, ← hpd]; exact congrArg Fin.val (congrFun hbox ⟨p, hp⟩)
    set q := 2 ^ u / p ^ c
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (Nat.pow_pos hp0)).mpr (by
      simpa using Nat.pow_log_le_self p (by positivity : 2 ^ u ≠ 0))
    have hA1 : q * p ^ c ≤ 2 ^ u := Nat.div_mul_le_self _ _
    have hA2 : 2 ^ u < (q + 1) * p ^ c := by
      simpa [q, mul_comm] using Nat.lt_mul_div_succ (2 ^ u) (Nat.pow_pos hp0 (n := c))
    have hB1 : q * (p ^ c * p ^ a) ≤ 2 ^ u * y := he ▸ Nat.div_mul_le_self _ _
    have hB2 : 2 ^ u * y < (q + 1) * (p ^ c * p ^ a) := by
      simpa [← he, mul_comm] using
        Nat.lt_mul_div_succ (2 ^ u * y) (Nat.mul_pos (Nat.pow_pos hp0 (n := c)) (Nat.pow_pos hp0 (n := a)))
    have hqp : 0 < q * p ^ c := Nat.mul_pos (by omega) (Nat.pow_pos hp0)
    exact ⟨a, by nlinarith, by nlinarith⟩
  set I := Ico (2 * y) (4 * y)
  have hmult : ∀ p ∈ S, (y : ℝ) / (2 * p) ≤ ((I.filter (p ∣ ·)).card : ℝ) := fun p hp => by
    have hp0 := (hS p hp).pos
    have hpy : p ≤ y := (le_sup (f := id) hp).trans (by omega)
    let f : ℕ ↪ ℕ := ⟨fun k => (2 * y / p + k + 1) * p, fun _ _ h => by
      have := Nat.eq_of_mul_eq_mul_right hp0 h; omega⟩
    have hsub : (range (y / p)).map f ⊆ I.filter (p ∣ ·) := fun m hm => by
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hm
      have hk' := mem_range.mp hk
      have h1 := Nat.lt_mul_div_succ (2 * y) hp0
      have h2 := Nat.div_mul_le_self (2 * y) p
      have h3 := Nat.div_mul_le_self y p
      change (2 * y / p + k + 1) * p ∈ I.filter (p ∣ ·)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩, dvd_mul_left _ _⟩
    have hcard : y / p ≤ (I.filter (p ∣ ·)).card := by simpa using card_le_card hsub
    have hq1 : 1 ≤ y / p := (Nat.le_div_iff_mul_le hp0).mpr (by simpa using hpy)
    have hround : y ≤ 2 * (y / p) * p := by have := Nat.lt_mul_div_succ y hp0; nlinarith
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    refine le_trans (b := ((y / p : ℕ) : ℝ)) ((div_le_iff₀ (by positivity)).mpr ?_) (by exact_mod_cast hcard)
    have : (y : ℝ) ≤ 2 * ((y / p : ℕ) : ℝ) * p := by exact_mod_cast hround
    linarith
  let term (p m : ℕ) : ℝ := if p ∣ m then 1 / 8 else 0
  have hmain : (y : ℝ) / 16 * ∑ p ∈ S, (1 / p : ℝ) ≤ Erdos878.H (4 * y) := by
    rw [mul_sum]
    calc ∑ p ∈ S, (y : ℝ) / 16 * (1 / p)
        ≤ ∑ p ∈ S, ∑ m ∈ I, term p m := sum_le_sum fun p hp => by
          rw [show ∑ m ∈ I, term p m = ((I.filter (p ∣ ·)).card : ℝ) * (1 / 8) by
            simp only [term, ← sum_filter, sum_const, nsmul_eq_mul]]
          have hpR : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
          have := hmult p hp
          calc (y : ℝ) / 16 * (1 / p) = (y : ℝ) / (2 * p) * (1 / 8) := by field_simp; ring
            _ ≤ _ := by gcongr
      _ = ∑ m ∈ I, ∑ p ∈ S, term p m := sum_comm
      _ ≤ ∑ m ∈ I, (Erdos878.f m : ℝ) / m := sum_le_sum fun m hm => by
          obtain ⟨hml, hmr⟩ := mem_Ico.mp hm
          rw [Erdos878.f, Nat.cast_sum, sum_div, show ∑ p ∈ S, term p m =
            ∑ p ∈ S.filter (· ∣ m), (1 / 8 : ℝ) by simp only [term, ← sum_filter]]
          refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (fun p hp => Nat.mem_primeFactors.mpr
              ⟨hS p (mem_filter.mp hp).1, (mem_filter.mp hp).2, by omega⟩) fun _ _ _ => by positivity)
          obtain ⟨a, ha, hy'⟩ := halign p (mem_filter.mp hp).1
          have hpow := Nat.pow_le_pow_right (hS p (mem_filter.mp hp).1).pos
            (Nat.le_log_of_pow_le (hS p (mem_filter.mp hp).1).one_lt (ha.trans hml))
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]
          have : (m : ℝ) ≤ 8 * ((p ^ Nat.log p m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 8 * p ^ Nat.log p m)
          linarith
      _ ≤ Erdos878.H (4 * y) := sum_le_sum_of_subset_of_nonneg
          (fun m hm => mem_Ico.mpr ⟨by have := (mem_Ico.mp hm).1; omega, (mem_Ico.mp hm).2⟩)
          fun _ _ _ => by positivity
  refine ⟨4 * y, by omega, (le_div_iff₀ (by positivity)).mpr ?_⟩
  push_cast; nlinarith
